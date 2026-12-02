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
def q11EdgeS002G030082P03U : Rat := ((138734764362846202239 : Rat) / 78688868210982711250)
def q11EdgeS002G030082P03LogArgument : Rat := ((19478349005721838421171255296265288613121 : Rat) / 6191937980325405476180434446400876562500)
def q11EdgeS002G030082P03AtanArgument : Rat := ((138734764362846202239 : Rat) / 15199150071875000000)
theorem q11EdgeS002G030082P03U_exact : q11EdgeS002G030082X - pinnedEdge 3 = q11EdgeS002G030082P03U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (20 : Int) * 314755472843930845000) * (78688868210982711250 : Int) = (138734764362846202239 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 3) = N3.frac (138734764362846202239) (78688868210982711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P03U = N3.frac (138734764362846202239) (78688868210982711250) := rfl
  have hInt9 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138734764362846202239 : Int) * 78688868210982711250 = (138734764362846202239 : Int) * 78688868210982711250 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 3) = q11EdgeS002G030082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P03LogArgument_exact : q11EdgeS002G030082P03U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P03LogArgument := by
  have hBridge1 : q11EdgeS002G030082P03U = N3.frac (138734764362846202239) (78688868210982711250) := rfl
  have hInt2 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138734764362846202239 : Int) * (138734764362846202239 : Int) * (6191937980325405476180434446400876562500 : Int) = (19247334842814460603505239671265288613121 : Int) * 78688868210982711250 * 78688868210982711250 := rfl
  have hBridge6 : (q11EdgeS002G030082P03U * q11EdgeS002G030082P03U) = N3.frac (19247334842814460603505239671265288613121) (6191937980325405476180434446400876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03U ^ 2) = (q11EdgeS002G030082P03U * q11EdgeS002G030082P03U) := pow_two q11EdgeS002G030082P03U
  have hBridge8 : (q11EdgeS002G030082P03U ^ 2) = N3.frac (19247334842814460603505239671265288613121) (6191937980325405476180434446400876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19247334842814460603505239671265288613121 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 6191937980325405476180434446400876562500) * (6191937980325405476180434446400876562500 : Int) = (19478349005721838421171255296265288613121 : Int) * 6191937980325405476180434446400876562500 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P03U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (19478349005721838421171255296265288613121) (6191937980325405476180434446400876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P03LogArgument = N3.frac (19478349005721838421171255296265288613121) (6191937980325405476180434446400876562500) := rfl
  have hInt23 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19478349005721838421171255296265288613121 : Int) * 6191937980325405476180434446400876562500 = (19478349005721838421171255296265288613121 : Int) * 6191937980325405476180434446400876562500 := rfl
  have hBridge26 : ((q11EdgeS002G030082P03U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P03AtanArgument_exact : q11EdgeS002G030082P03U / q11EdgeS002G030082Y = q11EdgeS002G030082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P03U = N3.frac (138734764362846202239) (78688868210982711250) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15199150071875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138734764362846202239 : Int) * 62951094568786169 * (15199150071875000000 : Int) = (138734764362846202239 : Int) * 78688868210982711250 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P03U / q11EdgeS002G030082Y) = N3.frac (138734764362846202239) (15199150071875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P03AtanArgument = N3.frac (138734764362846202239) (15199150071875000000) := rfl
  have hInt10 : (15199150071875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15199150071875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138734764362846202239 : Int) * 15199150071875000000 = (138734764362846202239 : Int) * 15199150071875000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P03U / q11EdgeS002G030082Y) = q11EdgeS002G030082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P03LogK : Int := 2
def q11EdgeS002G030082P03LogDown : Rat := ((864699843963 : Rat) / 1099511627776)
def q11EdgeS002G030082P03LogUp : Rat := ((216174960991 : Rat) / 274877906944)
def q11EdgeS002G030082P03LogY : Rat := ((-234811783813 : Rat) / 1964211471739)
theorem q11EdgeS002G030082P03LogK_exact : logRed q11EdgeS002G030082P03LogArgument = q11EdgeS002G030082P03LogK := by
  have hBridge1 : q11EdgeS002G030082P03LogArgument = N3.frac (19478349005721838421171255296265288613121) (6191937980325405476180434446400876562500) := rfl
  have hInt2 : (6191937980325405476180434446400876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-745127242609644048280095404410694771719 : Int) * 19478349005721838421171255296265288613121 + (2343991256265630043130682739228842960290 : Int) * 6191937980325405476180434446400876562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P03LogArgument.num = (19478349005721838421171255296265288613121 : Int) ∧ q11EdgeS002G030082P03LogArgument.den = (6191937980325405476180434446400876562500 : Nat) := N3.canonical hInt2 (-745127242609644048280095404410694771719) (2343991256265630043130682739228842960290) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19478349005721838421171255296265288613121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19478349005721838421171255296265288613121 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19478349005721838421171255296265288613121 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6191937980325405476180434446400876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6191937980325405476180434446400876562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6191937980325405476180434446400876562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12383875960650810952360868892801753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19478349005721838421171255296265288613121 : Int) * 1 * (12383875960650810952360868892801753125000 : Int) = (19478349005721838421171255296265288613121 : Int) * 6191937980325405476180434446400876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P03LogArgument / pow2z (1 : Int)) = N3.frac (19478349005721838421171255296265288613121) (12383875960650810952360868892801753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12383875960650810952360868892801753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12383875960650810952360868892801753124999 rfl
  have hInt41 : (4 : Int) * 12383875960650810952360868892801753125000 < (19478349005721838421171255296265288613121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8899543174562271454070290317588853339362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19478349005721838421171255296265288613121 : Int) - (Nat.log2 6191937980325405476180434446400876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G030082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G030082P03LogDown_exact : rdn (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK) = q11EdgeS002G030082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogArgument = N3.frac (19478349005721838421171255296265288613121) (6191937980325405476180434446400876562500) := rfl
  have hInt10 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19478349005721838421171255296265288613121 : Int) * 1 * (24767751921301621904721737785603506250000 : Int) = (19478349005721838421171255296265288613121 : Int) * 6191937980325405476180434446400876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK) = N3.frac (19478349005721838421171255296265288613121) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24767751921301621904721737785603506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864699843963 : Int) * 24767751921301621904721737785603506250000 ≤ (19478349005721838421171255296265288613121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6443783461555255112355614378412952898896 rfl
  have hInt18 : (19478349005721838421171255296265288613121 : Int) * 1099511627776 < ((864699843963 : Int)+1) * 24767751921301621904721737785603506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18323968459746366792366123407190553351103 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK)) = N3.frac (864699843963) 1099511627776 := root129_rdn_cert (864699843963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P03LogDown = N3.frac (864699843963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864699843963 : Int) * 1099511627776 = (864699843963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK)) = q11EdgeS002G030082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P03LogUp_exact : rup (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK) = q11EdgeS002G030082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogArgument = N3.frac (19478349005721838421171255296265288613121) (6191937980325405476180434446400876562500) := rfl
  have hInt10 : (6191937980325405476180434446400876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19478349005721838421171255296265288613121 : Int) * 1 * (24767751921301621904721737785603506250000 : Int) = (19478349005721838421171255296265288613121 : Int) * 6191937980325405476180434446400876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK) = N3.frac (19478349005721838421171255296265288613121) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24767751921301621904721737785603506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864699843964 : Int)-1) * 24767751921301621904721737785603506250000 < (19478349005721838421171255296265288613121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6443783461555255112355614378412952898895 rfl
  have hInt18 : (19478349005721838421171255296265288613121 : Int) * 1099511627776 ≤ (864699843964 : Int) * 24767751921301621904721737785603506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18323968459746366792366123407190553351104 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK)) = N3.frac (864699843964) 1099511627776 := root129_rup_cert (864699843964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P03LogUp = N3.frac (216174960991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864699843964 : Int) * 274877906944 = (216174960991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P03LogArgument / pow2z q11EdgeS002G030082P03LogK)) = q11EdgeS002G030082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P03LogY_exact : logCoordinate q11EdgeS002G030082P03LogDown = q11EdgeS002G030082P03LogY := by
  have hBridge1 : q11EdgeS002G030082P03LogDown = N3.frac (864699843963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((864699843963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-234811783813 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P03LogDown - (1 : Rat)) = N3.frac (-234811783813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((864699843963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1964211471739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P03LogDown + (1 : Rat)) = N3.frac (1964211471739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-234811783813 : Int) * 1099511627776 * (1964211471739 : Int) = (-234811783813 : Int) * 1099511627776 * (1964211471739 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P03LogDown - (1 : Rat)) / (q11EdgeS002G030082P03LogDown + (1 : Rat))) = N3.frac (-234811783813) (1964211471739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P03LogDown = ((q11EdgeS002G030082P03LogDown - (1 : Rat)) / (q11EdgeS002G030082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P03LogDown = N3.frac (-234811783813) (1964211471739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt23 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-234811783813 : Int) * 1964211471739 = (-234811783813 : Int) * 1964211471739 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P03LogDown = q11EdgeS002G030082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P03LogH0 : Rat := ((2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988 : Rat) / 2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465)
def q11EdgeS002G030082P03LogH1 : Rat := ((258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467 : Rat) / 767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665)
def q11EdgeS002G030082P03LogH2 : Rat := ((40208955189056668257867722208607250830621139920357810555243268626264206295648 : Rat) / 198990662490655019135039944794483353230633444733102013609592297786075828838865)
def q11EdgeS002G030082P03LogH3 : Rat := ((1490200288055244553432105947006552508063732239394175 : Rat) / 10315403182383519031475669536316404334021190799050213)
def q11EdgeS002G030082P03LogH4 : Rat := ((42935622927178959791896052 : Rat) / 381954543865397751172727979)
def q11EdgeS002G030082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P03LogP1 : Rat := ((55136573817443048818969 : Rat) / 3858126705711088395684121)
def q11EdgeS002G030082P03LogP2 : Rat := ((3040041772326346337312434168925335825734222961 : Rat) / 14885141677321095283514674655579227033219611542641)
def q11EdgeS002G030082P03LogP3 : Rat := ((167617487587981989557980221279293959173210563589846064017155972147209 : Rat) / 57428762623565662088034616102303998046358858508831749959478296619358103561)
def q11EdgeS002G030082P03LogP4 : Rat := ((9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521 : Rat) / 221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881)
def q11EdgeS002G030082P03LogP5 : Rat := ((509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849 : Rat) / 854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601)
def q11EdgeS002G030082P03LogP6 : Rat := ((28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681 : Rat) / 3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721)
theorem q11EdgeS002G030082P03LogH6_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 6 0 = q11EdgeS002G030082P03LogH6 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P03LogH5_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 5 1 = q11EdgeS002G030082P03LogH5 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55136573817443048818969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3858126705711088395684121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH6)) = q11EdgeS002G030082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 5 0 q11EdgeS002G030082P03LogH6 q11EdgeS002G030082P03LogH5 q11EdgeS002G030082P03LogH6_exact hBridge32
theorem q11EdgeS002G030082P03LogH4_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 4 2 = q11EdgeS002G030082P03LogH4 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH4 = N3.frac (42935622927178959791896052) (381954543865397751172727979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42439393762821972352525331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55136573817443048818969 : Int) * (1 : Int) * (42439393762821972352525331 : Int) = (55136573817443048818969 : Int) * 3858126705711088395684121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH5) = N3.frac (55136573817443048818969) (42439393762821972352525331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42439393762821972352525331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381954543865397751172727979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42439393762821972352525331 + (55136573817443048818969 : Int) * 9) * (381954543865397751172727979 : Int) = (42935622927178959791896052 : Int) * 9 * 42439393762821972352525331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH5)) = N3.frac (42935622927178959791896052) (381954543865397751172727979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381954543865397751172727979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381954543865397751172727979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42935622927178959791896052 : Int) * 381954543865397751172727979 = (42935622927178959791896052 : Int) * 381954543865397751172727979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH5)) = q11EdgeS002G030082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 4 1 q11EdgeS002G030082P03LogH5 q11EdgeS002G030082P03LogH4 q11EdgeS002G030082P03LogH5_exact hBridge32
theorem q11EdgeS002G030082P03LogH3_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 3 3 = q11EdgeS002G030082P03LogH3 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH3 = N3.frac (1490200288055244553432105947006552508063732239394175) (10315403182383519031475669536316404334021190799050213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P03LogH4 = N3.frac (42935622927178959791896052) (381954543865397751172727979) := rfl
  have hInt19 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381954543865397751172727979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1473629026054788433067952790902343476288741542721459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55136573817443048818969 : Int) * (42935622927178959791896052 : Int) * (1473629026054788433067952790902343476288741542721459 : Int) = (2367323142922302909164736586315575967855813810388 : Int) * 3858126705711088395684121 * 381954543865397751172727979 := rfl
  have hBridge23 : ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH4) = N3.frac (2367323142922302909164736586315575967855813810388) (1473629026054788433067952790902343476288741542721459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1473629026054788433067952790902343476288741542721459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10315403182383519031475669536316404334021190799050213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1473629026054788433067952790902343476288741542721459 + (2367323142922302909164736586315575967855813810388 : Int) * 7) * (10315403182383519031475669536316404334021190799050213 : Int) = (1490200288055244553432105947006552508063732239394175 : Int) * 7 * 1473629026054788433067952790902343476288741542721459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH4)) = N3.frac (1490200288055244553432105947006552508063732239394175) (10315403182383519031475669536316404334021190799050213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10315403182383519031475669536316404334021190799050213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10315403182383519031475669536316404334021190799050213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1490200288055244553432105947006552508063732239394175 : Int) * 10315403182383519031475669536316404334021190799050213 = (1490200288055244553432105947006552508063732239394175 : Int) * 10315403182383519031475669536316404334021190799050213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH4)) = q11EdgeS002G030082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 3 2 q11EdgeS002G030082P03LogH4 q11EdgeS002G030082P03LogH3 q11EdgeS002G030082P03LogH4_exact hBridge32
theorem q11EdgeS002G030082P03LogH2_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 2 4 = q11EdgeS002G030082P03LogH2 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH2 = N3.frac (40208955189056668257867722208607250830621139920357810555243268626264206295648) (198990662490655019135039944794483353230633444733102013609592297786075828838865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P03LogH3 = N3.frac (1490200288055244553432105947006552508063732239394175) (10315403182383519031475669536316404334021190799050213) := rfl
  have hInt19 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10315403182383519031475669536316404334021190799050213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39798132498131003827007988958896670646126688946620402721918459557215165767773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55136573817443048818969 : Int) * (1490200288055244553432105947006552508063732239394175 : Int) * (39798132498131003827007988958896670646126688946620402721918459557215165767773 : Int) = (82164538185132886171946649942116036898890194747481566664961813809808105575 : Int) * 3858126705711088395684121 * 10315403182383519031475669536316404334021190799050213 := rfl
  have hBridge23 : ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH3) = N3.frac (82164538185132886171946649942116036898890194747481566664961813809808105575) (39798132498131003827007988958896670646126688946620402721918459557215165767773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39798132498131003827007988958896670646126688946620402721918459557215165767773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198990662490655019135039944794483353230633444733102013609592297786075828838865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39798132498131003827007988958896670646126688946620402721918459557215165767773 + (82164538185132886171946649942116036898890194747481566664961813809808105575 : Int) * 5) * (198990662490655019135039944794483353230633444733102013609592297786075828838865 : Int) = (40208955189056668257867722208607250830621139920357810555243268626264206295648 : Int) * 5 * 39798132498131003827007988958896670646126688946620402721918459557215165767773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH3)) = N3.frac (40208955189056668257867722208607250830621139920357810555243268626264206295648) (198990662490655019135039944794483353230633444733102013609592297786075828838865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198990662490655019135039944794483353230633444733102013609592297786075828838865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198990662490655019135039944794483353230633444733102013609592297786075828838865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40208955189056668257867722208607250830621139920357810555243268626264206295648 : Int) * 198990662490655019135039944794483353230633444733102013609592297786075828838865 = (40208955189056668257867722208607250830621139920357810555243268626264206295648 : Int) * 198990662490655019135039944794483353230633444733102013609592297786075828838865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH3)) = q11EdgeS002G030082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 2 3 q11EdgeS002G030082P03LogH3 q11EdgeS002G030082P03LogH2 q11EdgeS002G030082P03LogH3_exact hBridge32
theorem q11EdgeS002G030082P03LogH1_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 1 5 = q11EdgeS002G030082P03LogH1 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH1 = N3.frac (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467) (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P03LogH2 = N3.frac (40208955189056668257867722208607250830621139920357810555243268626264206295648) (198990662490655019135039944794483353230633444733102013609592297786075828838865) := rfl
  have hInt19 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198990662490655019135039944794483353230633444733102013609592297786075828838865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55136573817443048818969 : Int) * (40208955189056668257867722208607250830621139920357810555243268626264206295648 : Int) * (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) = (2216984025903682710104493457561386283250726659906370563034071263690771767660265645502261020844546912 : Int) * 3858126705711088395684121 * 198990662490655019135039944794483353230633444733102013609592297786075828838865 := rfl
  have hBridge23 : ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH2) = N3.frac (2216984025903682710104493457561386283250726659906370563034071263690771767660265645502261020844546912) (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 + (2216984025903682710104493457561386283250726659906370563034071263690771767660265645502261020844546912 : Int) * 3) * (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) = (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467 : Int) * 3 * 767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH2)) = N3.frac (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467) (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467 : Int) * 767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 = (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467 : Int) * 767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH2)) = q11EdgeS002G030082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 1 4 q11EdgeS002G030082P03LogH2 q11EdgeS002G030082P03LogH1 q11EdgeS002G030082P03LogH2_exact hBridge32
theorem q11EdgeS002G030082P03LogH0_exact : hsum (q11EdgeS002G030082P03LogY ^ 2) 0 6 = q11EdgeS002G030082P03LogH0 := by
  have hBridge1 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt2 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge6 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge8 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P03LogH0 = N3.frac (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988) (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P03LogH1 = N3.frac (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467) (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665) := rfl
  have hInt19 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55136573817443048818969 : Int) * (258127380406682980448032454565068455192429177248792511676540199705003824663628534052454330545093934467 : Int) * (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) = (14232259364096278662623251848940889206850364002558268336780647035182487280456833209567494921822958255582519460201769832504523 : Int) * 3858126705711088395684121 * 767731189142337893213783883322521206727535351766658423340518385323939158687904805220856208572748162665 := rfl
  have hBridge23 : ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH1) = N3.frac (14232259364096278662623251848940889206850364002558268336780647035182487280456833209567494921822958255582519460201769832504523) (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 + (14232259364096278662623251848940889206850364002558268336780647035182487280456833209567494921822958255582519460201769832504523 : Int) * 1) * (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) = (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988 : Int) * 1 * 2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH1)) = N3.frac (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988) (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988 : Int) * 2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 = (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988 : Int) * 2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P03LogY ^ 2) * q11EdgeS002G030082P03LogH1)) = q11EdgeS002G030082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 0 5 q11EdgeS002G030082P03LogH1 q11EdgeS002G030082P03LogH0 q11EdgeS002G030082P03LogH1_exact hBridge32
theorem q11EdgeS002G030082P03LogP0_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P03LogP0 := by
  have hBridge1 : q11EdgeS002G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P03LogP1_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P03LogP1 := by
  have hBridge1 : q11EdgeS002G030082P03LogP1 = N3.frac (55136573817443048818969) (3858126705711088395684121) := rfl
  have hBridge2 : q11EdgeS002G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt4 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge8 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge10 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55136573817443048818969 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1 * 3858126705711088395684121 := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogP0 * (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55136573817443048818969 : Int) * 3858126705711088395684121 = (55136573817443048818969 : Int) * 3858126705711088395684121 := rfl
  have hBridge19 : (q11EdgeS002G030082P03LogP0 * (q11EdgeS002G030082P03LogY ^ 2)) = q11EdgeS002G030082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 0 q11EdgeS002G030082P03LogP0 q11EdgeS002G030082P03LogP1 q11EdgeS002G030082P03LogP0_exact hBridge19
theorem q11EdgeS002G030082P03LogP2_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P03LogP2 := by
  have hBridge1 : q11EdgeS002G030082P03LogP2 = N3.frac (3040041772326346337312434168925335825734222961) (14885141677321095283514674655579227033219611542641) := rfl
  have hBridge2 : q11EdgeS002G030082P03LogP1 = N3.frac (55136573817443048818969) (3858126705711088395684121) := rfl
  have hBridge3 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt4 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge8 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge10 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge9.trans hBridge8
  have hInt11 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14885141677321095283514674655579227033219611542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55136573817443048818969 : Int) * (55136573817443048818969 : Int) * (14885141677321095283514674655579227033219611542641 : Int) = (3040041772326346337312434168925335825734222961 : Int) * 3858126705711088395684121 * 3858126705711088395684121 := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogP1 * (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (3040041772326346337312434168925335825734222961) (14885141677321095283514674655579227033219611542641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14885141677321095283514674655579227033219611542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14885141677321095283514674655579227033219611542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3040041772326346337312434168925335825734222961 : Int) * 14885141677321095283514674655579227033219611542641 = (3040041772326346337312434168925335825734222961 : Int) * 14885141677321095283514674655579227033219611542641 := rfl
  have hBridge19 : (q11EdgeS002G030082P03LogP1 * (q11EdgeS002G030082P03LogY ^ 2)) = q11EdgeS002G030082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 1 q11EdgeS002G030082P03LogP1 q11EdgeS002G030082P03LogP2 q11EdgeS002G030082P03LogP1_exact hBridge19
theorem q11EdgeS002G030082P03LogP3_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P03LogP3 := by
  have hBridge1 : q11EdgeS002G030082P03LogP3 = N3.frac (167617487587981989557980221279293959173210563589846064017155972147209) (57428762623565662088034616102303998046358858508831749959478296619358103561) := rfl
  have hBridge2 : q11EdgeS002G030082P03LogP2 = N3.frac (3040041772326346337312434168925335825734222961) (14885141677321095283514674655579227033219611542641) := rfl
  have hBridge3 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt4 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge8 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge10 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge9.trans hBridge8
  have hInt11 : (14885141677321095283514674655579227033219611542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57428762623565662088034616102303998046358858508831749959478296619358103561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3040041772326346337312434168925335825734222961 : Int) * (55136573817443048818969 : Int) * (57428762623565662088034616102303998046358858508831749959478296619358103561 : Int) = (167617487587981989557980221279293959173210563589846064017155972147209 : Int) * 14885141677321095283514674655579227033219611542641 * 3858126705711088395684121 := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogP2 * (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (167617487587981989557980221279293959173210563589846064017155972147209) (57428762623565662088034616102303998046358858508831749959478296619358103561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57428762623565662088034616102303998046358858508831749959478296619358103561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57428762623565662088034616102303998046358858508831749959478296619358103561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167617487587981989557980221279293959173210563589846064017155972147209 : Int) * 57428762623565662088034616102303998046358858508831749959478296619358103561 = (167617487587981989557980221279293959173210563589846064017155972147209 : Int) * 57428762623565662088034616102303998046358858508831749959478296619358103561 := rfl
  have hBridge19 : (q11EdgeS002G030082P03LogP2 * (q11EdgeS002G030082P03LogY ^ 2)) = q11EdgeS002G030082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 2 q11EdgeS002G030082P03LogP2 q11EdgeS002G030082P03LogP3 q11EdgeS002G030082P03LogP2_exact hBridge19
theorem q11EdgeS002G030082P03LogP4_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P03LogP4 := by
  have hBridge1 : q11EdgeS002G030082P03LogP4 = N3.frac (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521) (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881) := rfl
  have hBridge2 : q11EdgeS002G030082P03LogP3 = N3.frac (167617487587981989557980221279293959173210563589846064017155972147209) (57428762623565662088034616102303998046358858508831749959478296619358103561) := rfl
  have hBridge3 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt4 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge8 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge10 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge9.trans hBridge8
  have hInt11 : (57428762623565662088034616102303998046358858508831749959478296619358103561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167617487587981989557980221279293959173210563589846064017155972147209 : Int) * (55136573817443048818969 : Int) * (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 : Int) = (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521 : Int) * 57428762623565662088034616102303998046358858508831749959478296619358103561 * 3858126705711088395684121 := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogP3 * (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521) (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521 : Int) * 221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 = (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521 : Int) * 221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 := rfl
  have hBridge19 : (q11EdgeS002G030082P03LogP3 * (q11EdgeS002G030082P03LogY ^ 2)) = q11EdgeS002G030082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 3 q11EdgeS002G030082P03LogP3 q11EdgeS002G030082P03LogP4 q11EdgeS002G030082P03LogP3_exact hBridge19
theorem q11EdgeS002G030082P03LogP5_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P03LogP5 := by
  have hBridge1 : q11EdgeS002G030082P03LogP5 = N3.frac (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849) (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601) := rfl
  have hBridge2 : q11EdgeS002G030082P03LogP4 = N3.frac (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521) (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881) := rfl
  have hBridge3 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt4 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge8 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge10 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge9.trans hBridge8
  have hInt11 : (221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9241853977489112979244506108943491580982760999161587064251263984280299140240839006459607521 : Int) * (55136573817443048818969 : Int) * (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 : Int) = (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849 : Int) * 221567442753921469902967931694811315072881775401633022609096215100703941901271228057967159761254881 * 3858126705711088395684121 := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogP4 * (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849) (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849 : Int) * 854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 = (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849 : Int) * 854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 := rfl
  have hBridge19 : (q11EdgeS002G030082P03LogP4 * (q11EdgeS002G030082P03LogY ^ 2)) = q11EdgeS002G030082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 4 q11EdgeS002G030082P03LogP4 q11EdgeS002G030082P03LogP5 q11EdgeS002G030082P03LogP4_exact hBridge19
theorem q11EdgeS002G030082P03LogP6_exact : (q11EdgeS002G030082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P03LogP6 := by
  have hBridge1 : q11EdgeS002G030082P03LogP6 = N3.frac (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681) (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721) := rfl
  have hBridge2 : q11EdgeS002G030082P03LogP5 = N3.frac (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849) (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601) := rfl
  have hBridge3 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hInt4 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge8 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge10 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge9.trans hBridge8
  have hInt11 : (854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (509564164039858126583778006584979954878023154828055127159989474052832431593231486953210819734498474131182319865849 : Int) * (55136573817443048818969 : Int) * (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 : Int) = (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681 : Int) * 854835268005017203909213674523965226815675531246853286512095542890091667604954839606245274544757289105280972819235445444601 * 3858126705711088395684121 := rfl
  have hBridge15 : (q11EdgeS002G030082P03LogP5 * (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681) (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681 : Int) * 3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 = (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681 : Int) * 3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 := rfl
  have hBridge19 : (q11EdgeS002G030082P03LogP5 * (q11EdgeS002G030082P03LogY ^ 2)) = q11EdgeS002G030082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03LogY ^ 2) 5 q11EdgeS002G030082P03LogP5 q11EdgeS002G030082P03LogP6 q11EdgeS002G030082P03LogP5_exact hBridge19
def q11EdgeS002G030082P03LogPositive : QI := ⟨((1260101261663 : Rat) / 1099511627776), ((630050630835 : Rat) / 549755813888)⟩
theorem q11EdgeS002G030082P03LogPositive_exact : logPos q11EdgeS002G030082P03LogArgument q11EdgeS002G030082P03LogK = q11EdgeS002G030082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P03LogArgument q11EdgeS002G030082P03LogK q11EdgeS002G030082P03LogDown q11EdgeS002G030082P03LogUp q11EdgeS002G030082P03LogY q11EdgeS002G030082P03LogH0 q11EdgeS002G030082P03LogP6 q11EdgeS002G030082P03LogPositive
    q11EdgeS002G030082P03LogDown_exact q11EdgeS002G030082P03LogUp_exact q11EdgeS002G030082P03LogY_exact q11EdgeS002G030082P03LogH0_exact q11EdgeS002G030082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03LogDown = N3.frac (864699843963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P03LogUp = N3.frac (216174960991) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G030082P03LogY = N3.frac (-234811783813) (1964211471739) := rfl
  have hBridge7 : q11EdgeS002G030082P03LogH0 = N3.frac (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988) (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465) := rfl
  have hBridge8 : q11EdgeS002G030082P03LogP6 = N3.frac (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681) (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (864699843963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864699843962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1964211471739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964211471738 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-234811783813 : Int) * 1 < (0 : Int) * 1964211471739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234811783812 rfl
  have hBridge16 : q11EdgeS002G030082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082P03LogY) = N3.frac (234811783813) (1964211471739) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-234811783813) (1964211471739))
  have hInt18 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-234811783813 : Int) * (2976236463001480890208048634074480400123166079772904906101191703149350115531625352445207371219406965005381090278852588298046988 : Int) * (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) = (-698855392926671503890383104456886837054026612096730058946440090901574470579658585822873964178725426456910000952236169849136502956371805244 : Int) * 1964211471739 * 2962004203637384611545425382225539510916315715770346637764411056114167628251168519235639876297584006749798570818650818465542465 := rfl
  have hBridge22 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0) = N3.frac (-698855392926671503890383104456886837054026612096730058946440090901574470579658585822873964178725426456910000952236169849136502956371805244) (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-698855392926671503890383104456886837054026612096730058946440090901574470579658585822873964178725426456910000952236169849136502956371805244 : Int) * (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) = (-1397710785853343007780766208913773674108053224193460117892880181803148941159317171645747928357450852913820001904472339698273005912743610488 : Int) * 1 * 5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) = N3.frac (-1397710785853343007780766208913773674108053224193460117892880181803148941159317171645747928357450852913820001904472339698273005912743610488) (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6478092740065318183268662697452499672604341454385738208528965454760829180458084404725043293078234333299309224893806317865336999363256644178506098712029201443819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234811783813 : Int) * (28095622145307296327660591017639119114049005381155528530402086459412459974061389676691022480763099246253640827878041851067810985966489681 : Int) * (6478092740065318183268662697452499672604341454385738208528965454760829180458084404725043293078234333299309224893806317865336999363256644178506098712029201443819 : Int) = (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * 1964211471739 * 3298062776473852387686460967090139256153813870119725901198796131954225227586969917221439811177841508919120017603530544118448398604084558678400880721 := rfl
  have hBridge32 : ((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) = N3.frac (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653) (6478092740065318183268662697452499672604341454385738208528965454760829180458084404725043293078234333299309224893806317865336999363256644178506098712029201443819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1964211471739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-234811783813 : Int) * (-234811783813 : Int) * (3858126705711088395684121 : Int) = (55136573817443048818969 : Int) * 1964211471739 * 1964211471739 := rfl
  have hBridge37 : (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) = N3.frac (55136573817443048818969) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082P03LogY ^ 2) = (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogY) := pow_two q11EdgeS002G030082P03LogY
  have hBridge39 : (q11EdgeS002G030082P03LogY ^ 2) = N3.frac (55136573817443048818969) (3858126705711088395684121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3858126705711088395684121 - (55136573817443048818969 : Int) * 1) * (3858126705711088395684121 : Int) = (3802990131893645346865152 : Int) * 1 * 3858126705711088395684121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2)) = N3.frac (3802990131893645346865152) (3858126705711088395684121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6478092740065318183268662697452499672604341454385738208528965454760829180458084404725043293078234333299309224893806317865336999363256644178506098712029201443819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3858126705711088395684121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6385514173884448865071723915724658394590239005801922917453121632171150519203760131445028174996451825263443817639943403056741870262290231925070252404397077168128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3802990131893645346865152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * 3858126705711088395684121 * (6385514173884448865071723915724658394590239005801922917453121632171150519203760131445028174996451825263443817639943403056741870262290231925070252404397077168128 : Int) = (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * 6478092740065318183268662697452499672604341454385738208528965454760829180458084404725043293078234333299309224893806317865336999363256644178506098712029201443819 * (3802990131893645346865152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))) = N3.frac (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653) (6385514173884448865071723915724658394590239005801922917453121632171150519203760131445028174996451825263443817639943403056741870262290231925070252404397077168128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6385514173884448865071723915724658394590239005801922917453121632171150519203760131445028174996451825263443817639943403056741870262290231925070252404397077168128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * (3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 : Int) = (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * 1 * 6385514173884448865071723915724658394590239005801922917453121632171150519203760131445028174996451825263443817639943403056741870262290231925070252404397077168128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2)))) = N3.frac (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653) (3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G030082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G030082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((216174960991 : Int) * 1099511627776 - (864699843963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G030082P03LogUp - q11EdgeS002G030082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864699843963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (864699843963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (864699843963 : Int) = (1 : Int) * 1099511627776 * (864699843963 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082P03LogUp - q11EdgeS002G030082P03LogDown) / q11EdgeS002G030082P03LogDown) = N3.frac (1) (864699843963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1397710785853343007780766208913773674108053224193460117892880181803148941159317171645747928357450852913820001904472339698273005912743610488 : Int) * 3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 - (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * 5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635) * (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) = (-885913387647882348540230855679905609037125048843755913254996362897280046359051125076547788402850318381061510921855214453202326463965314429649127620582266261854911 : Int) * 5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 * 3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) = N3.frac (-885913387647882348540230855679905609037125048843755913254996362897280046359051125076547788402850318381061510921855214453202326463965314429649127620582266261854911) (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-885913387647882348540230855679905609037125048843755913254996362897280046359051125076547788402850318381061510921855214453202326463965314429649127620582266261854911 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920) * (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 : Int) = (403045028309249469894195749027703457496787656347649901542875120179112771468974888603920881797404606325856184945512163436691386932958552270821300668582539902699525743331520771953 : Int) * 3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogK : Rat) * L2.lo)) = N3.frac (403045028309249469894195749027703457496787656347649901542875120179112771468974888603920881797404606325856184945512163436691386932958552270821300668582539902699525743331520771953) (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1397710785853343007780766208913773674108053224193460117892880181803148941159317171645747928357450852913820001904472339698273005912743610488 : Int) * 3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 + (6597183153275632137742167510073686507059831142647565629410528323671693150427818620353522335950867811479173160239849106662701176439909751837467333653 : Int) * 5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635) * (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) = (-885913387632642855456164145441721202088854833012447703315480486293341725931369513899059527389833681785015006277338324453048275027574474712072936093837716721116481 : Int) * 5818002636123691884924430801274033573970230748540847781497424157286572511496178751914341532763873384228010360729500942208540082836651896635 * 3192757086942224432535861957862329197295119502900961458726560816085575259601880065722514087498225912631721908819971701528370935131145115962535126202198538584064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) = N3.frac (-885913387632642855456164145441721202088854833012447703315480486293341725931369513899059527389833681785015006277338324453048275027574474712072936093837716721116481) (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864699843963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-885913387632642855456164145441721202088854833012447703315480486293341725931369513899059527389833681785015006277338324453048275027574474712072936093837716721116481 : Int) * 864699843963 + (1 : Int) * 3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920) * (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) = (-885913387628378214423597865786206573698815443259409514439950836639300878458083337636777514074686213961809400103378790081808617342379916304787423422915699023160641 : Int) * 3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 * 864699843963 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogUp - q11EdgeS002G030082P03LogDown) / q11EdgeS002G030082P03LogDown)) = N3.frac (-885913387628378214423597865786206573698815443259409514439950836639300878458083337636777514074686213961809400103378790081808617342379916304787423422915699023160641) (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-885913387628378214423597865786206573698815443259409514439950836639300878458083337636777514074686213961809400103378790081808617342379916304787423422915699023160641 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920) * (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 : Int) = (403045028311109529071976688012053239847086294377416783415128276107694046347536494336354959363345887393806540318951697264432341020307445699184360767022663695020514030449200236687 : Int) * 3687634435418269219578920561330990222875863025850610484829177742578839424840171475909503771060450929089638804687067315265268430076472608936728070763539312064593920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogUp - q11EdgeS002G030082P03LogDown) / q11EdgeS002G030082P03LogDown)) + ((q11EdgeS002G030082P03LogK : Rat) * L2.hi)) = N3.frac (403045028311109529071976688012053239847086294377416783415128276107694046347536494336354959363345887393806540318951697264432341020307445699184360767022663695020514030449200236687) (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260101261663 : Int) * 351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 ≤ (403045028309249469894195749027703457496787656347649901542875120179112771468974888603920881797404606325856184945512163436691386932958552270821300668582539902699525743331520771953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343855754663180714644282430662180920796475173721077016093795247279594177730904651206148686396614314732229021346407826417745447031494493594974243819290000977656781179599116566528 rfl
  have hInt115 : (403045028309249469894195749027703457496787656347649901542875120179112771468974888603920881797404606325856184945512163436691386932958552270821300668582539902699525743331520771953 : Int) * 1099511627776 < ((1260101261663 : Int)+1) * 351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7824470272185841483162843817779542047978926492032046561575249716221044517189094589053928488758889412214376622558401615822785512114420678929418935106372014343218820400883433471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogK : Rat) * L2.lo))) = N3.frac (1260101261663) 1099511627776 := root129_rdn_cert (1260101261663 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260101261670 : Int)-1) * 351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 < (403045028311109529071976688012053239847086294377416783415128276107694046347536494336354959363345887393806540318951697264432341020307445699184360767022663695020514030449200236687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278931099372589772107776164710588683554552401619396603949114609345270688607267519576074921741201990473738828382682871656598353621658463895967576658707763683446580717087843418111 rfl
  have hInt119 : (403045028311109529071976688012053239847086294377416783415128276107694046347536494336354959363345887393806540318951697264432341020307445699184360767022663695020514030449200236687 : Int) * 1099511627776 ≤ (1260101261670 : Int) * 351680224935366556127445274479960462844454100213109062655370496995815222248093745795202614885373204144443397968966228033568232543608914273903662754396372992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72749125562776784019669109769371779289901698593712458706255887650544533640826226219127693144171213670704569586283356376969878921950450377936086095688609308553419282912156581888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogUp - q11EdgeS002G030082P03LogDown) / q11EdgeS002G030082P03LogDown)) + ((q11EdgeS002G030082P03LogK : Rat) * L2.hi))) = N3.frac (1260101261670) 1099511627776 := root129_rup_cert (1260101261670 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082P03LogPositive.lo = N3.frac (1260101261663) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G030082P03LogPositive.hi = N3.frac (630050630835) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260101261663 : Int) * 1099511627776 = (1260101261663 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogK : Rat) * L2.lo))) = q11EdgeS002G030082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260101261670 : Int) * 549755813888 = (630050630835 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082P03LogY * q11EdgeS002G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P03LogY) * q11EdgeS002G030082P03LogP6) / ((1 : Rat) - (q11EdgeS002G030082P03LogY ^ 2))))) + ((q11EdgeS002G030082P03LogUp - q11EdgeS002G030082P03LogDown) / q11EdgeS002G030082P03LogDown)) + ((q11EdgeS002G030082P03LogK : Rat) * L2.hi))) = q11EdgeS002G030082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082P03LogValue : QI := ⟨((1260101261663 : Rat) / 1099511627776), ((630050630835 : Rat) / 549755813888)⟩
theorem q11EdgeS002G030082P03LogValue_exact : logI q11EdgeS002G030082P03LogArgument = q11EdgeS002G030082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P03LogArgument q11EdgeS002G030082P03LogK q11EdgeS002G030082P03LogPositive q11EdgeS002G030082P03LogValue q11EdgeS002G030082P03LogK_exact q11EdgeS002G030082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03LogArgument = N3.frac (19478349005721838421171255296265288613121) (6191937980325405476180434446400876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6191937980325405476180434446400876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6191937980325405476180434446400876562499 rfl
  have hInt7 : (0 : Int) * 6191937980325405476180434446400876562500 < (19478349005721838421171255296265288613121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19478349005721838421171255296265288613120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P03LogPositive.lo = N3.frac (1260101261663) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082P03LogPositive.hi = N3.frac (630050630835) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G030082P03LogValue.lo = N3.frac (1260101261663) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082P03LogValue.hi = N3.frac (630050630835) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1260101261663 : Int) * 1099511627776 = (1260101261663 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082P03LogPositive.lo = q11EdgeS002G030082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (630050630835 : Int) * 549755813888 = (630050630835 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G030082P03LogPositive.hi = q11EdgeS002G030082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P03AtanMagnitude : Rat := ((138734764362846202239 : Rat) / 15199150071875000000)
def q11EdgeS002G030082P03AtanReduced : Rat := ((15199150071875000000 : Rat) / 138734764362846202239)
def q11EdgeS002G030082P03AtanRatio : Rat := ((15199150071875000000 : Rat) / 138734764362846202239)
def q11EdgeS002G030082P03AtanDown : Rat := ((120457495373 : Rat) / 1099511627776)
def q11EdgeS002G030082P03AtanUp : Rat := ((60228747687 : Rat) / 549755813888)
def q11EdgeS002G030082P03AtanIndex : Nat := 0
theorem q11EdgeS002G030082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P03AtanArgument = q11EdgeS002G030082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P03AtanArgument = N3.frac (138734764362846202239) (15199150071875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15199150071875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15199150071874999999 rfl
  have hInt5 : (0 : Int) * 15199150071875000000 ≤ (138734764362846202239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138734764362846202239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P03AtanMagnitude = N3.frac (138734764362846202239) (15199150071875000000) := rfl
  have hInt8 : (15199150071875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15199150071875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138734764362846202239 : Int) * 15199150071875000000 = (138734764362846202239 : Int) * 15199150071875000000 := rfl
  have hBridge11 : q11EdgeS002G030082P03AtanArgument = q11EdgeS002G030082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P03AtanMagnitude = q11EdgeS002G030082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P03AtanMagnitude = N3.frac (138734764362846202239) (15199150071875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15199150071875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15199150071874999999 rfl
  have hInt5 : (1 : Int) * 15199150071875000000 < (138734764362846202239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123535614290971202238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15199150071875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15199150071875000000 * (138734764362846202239 : Int) = (15199150071875000000 : Int) * 1 * (138734764362846202239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P03AtanMagnitude) = N3.frac (15199150071875000000) (138734764362846202239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P03AtanReduced = N3.frac (15199150071875000000) (138734764362846202239) := rfl
  have hInt14 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15199150071875000000 : Int) * 138734764362846202239 = (15199150071875000000 : Int) * 138734764362846202239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P03AtanMagnitude) = q11EdgeS002G030082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P03AtanIndex_exact : atIdx q11EdgeS002G030082P03AtanReduced = q11EdgeS002G030082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P03AtanReduced = N3.frac (15199150071875000000) (138734764362846202239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (138734764362846202239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138734764362846202238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15199150071875000000 : Int) * 8 < (1 : Int) * 138734764362846202239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17141563787846202238 rfl
  have hBridge13 : q11EdgeS002G030082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082P03AtanIndex]
theorem q11EdgeS002G030082P03AtanRatio_exact : (q11EdgeS002G030082P03AtanReduced - (q11EdgeS002G030082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P03AtanReduced * ((q11EdgeS002G030082P03AtanIndex : Rat) / 4)) = q11EdgeS002G030082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P03AtanReduced = N3.frac (15199150071875000000) (138734764362846202239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15199150071875000000 : Int) * 1 - (0 : Int) * 138734764362846202239) * (138734764362846202239 : Int) = (15199150071875000000 : Int) * 138734764362846202239 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082P03AtanReduced - ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (15199150071875000000) (138734764362846202239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15199150071875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 138734764362846202239 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082P03AtanReduced * ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P03AtanReduced * ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15199150071875000000 : Int) * 1 * (138734764362846202239 : Int) = (15199150071875000000 : Int) * 138734764362846202239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P03AtanReduced - ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P03AtanReduced * ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15199150071875000000) (138734764362846202239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P03AtanRatio = N3.frac (15199150071875000000) (138734764362846202239) := rfl
  have hInt35 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (138734764362846202239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15199150071875000000 : Int) * 138734764362846202239 = (15199150071875000000 : Int) * 138734764362846202239 := rfl
  have hBridge38 : ((q11EdgeS002G030082P03AtanReduced - ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P03AtanReduced * ((q11EdgeS002G030082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P03AtanDown_exact : rdn q11EdgeS002G030082P03AtanRatio = q11EdgeS002G030082P03AtanDown := by
  have hBridge1 : q11EdgeS002G030082P03AtanRatio = N3.frac (15199150071875000000) (138734764362846202239) := rfl
  have hInt2 : 0 < (138734764362846202239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120457495373 : Int) * 138734764362846202239 ≤ (15199150071875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27196947085035259853 rfl
  have hInt4 : (15199150071875000000 : Int) * 1099511627776 < ((120457495373 : Int)+1) * 138734764362846202239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111537817277810942385 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P03AtanRatio) = N3.frac (120457495373) 1099511627776 := root129_rdn_cert (120457495373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120457495373 : Int) * 1099511627776 = (120457495373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P03AtanRatio) = q11EdgeS002G030082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P03AtanUp_exact : rup q11EdgeS002G030082P03AtanRatio = q11EdgeS002G030082P03AtanUp := by
  have hBridge1 : q11EdgeS002G030082P03AtanRatio = N3.frac (15199150071875000000) (138734764362846202239) := rfl
  have hInt2 : 0 < (138734764362846202239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120457495374 : Int)-1) * 138734764362846202239 < (15199150071875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27196947085035259852 rfl
  have hInt4 : (15199150071875000000 : Int) * 1099511627776 ≤ (120457495374 : Int) * 138734764362846202239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111537817277810942386 rfl
  have hBridge5 : (rup q11EdgeS002G030082P03AtanRatio) = N3.frac (120457495374) 1099511627776 := root129_rup_cert (120457495374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P03AtanUp = N3.frac (60228747687) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120457495374 : Int) * 549755813888 = (60228747687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P03AtanRatio) = q11EdgeS002G030082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P03AtanH0 : Rat := ((8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G030082P03AtanH1 : Rat := ((2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G030082P03AtanH2 : Rat := ((1214024878368903203262741440468785296037065916677424704563665510838635304413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G030082P03AtanH3 : Rat := ((143351228824026913425580008589906016235346548474799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G030082P03AtanH4 : Rat := ((13167593942037094074085775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G030082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P03AtanP1 : Rat := ((14510008191536316409129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082P03AtanP2 : Rat := ((210540337718451003460146629641979024914538641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082P03AtanP3 : Rat := ((3054942024943546549940863536950031643429546817415310621046835653689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082P03AtanP4 : Rat := ((44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082P03AtanP5 : Rat := ((643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082P03AtanP6 : Rat := ((9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082P03AtanH6_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 6 0 = q11EdgeS002G030082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P03AtanH5_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 5 1 = q11EdgeS002G030082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14510008191536316409129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH6)) = q11EdgeS002G030082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P03AtanDown ^ 2) 5 0 q11EdgeS002G030082P03AtanH6 q11EdgeS002G030082P03AtanH5 q11EdgeS002G030082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_601a7673c08f5e66 : q11EdgeS002G030082P03AtanH4 = N3.frac (13167593942037094074085775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanH4_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 4 2 = q11EdgeS002G030082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH4 = N3.frac (13167593942037094074085775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_601a7673c08f5e66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14510008191536316409129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14510008191536316409129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH5) = N3.frac (-14510008191536316409129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14510008191536316409129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13167593942037094074085775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH5)) = N3.frac (13167593942037094074085775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13167593942037094074085775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13167593942037094074085775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH5)) = q11EdgeS002G030082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P03AtanDown ^ 2) 4 1 q11EdgeS002G030082P03AtanH5 q11EdgeS002G030082P03AtanH4 q11EdgeS002G030082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36842c5f4e2be539 : q11EdgeS002G030082P03AtanH3 = N3.frac (143351228824026913425580008589906016235346548474799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanH3_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 3 3 = q11EdgeS002G030082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH3 = N3.frac (143351228824026913425580008589906016235346548474799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36842c5f4e2be539
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P03AtanH4 = N3.frac (13167593942037094074085775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_601a7673c08f5e66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14510008191536316409129 : Int) * (13167593942037094074085775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-191061895961782210940684264143714672941539039975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH4) = N3.frac (-191061895961782210940684264143714672941539039975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-191061895961782210940684264143714672941539039975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143351228824026913425580008589906016235346548474799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH4)) = N3.frac (143351228824026913425580008589906016235346548474799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143351228824026913425580008589906016235346548474799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143351228824026913425580008589906016235346548474799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH4)) = q11EdgeS002G030082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P03AtanDown ^ 2) 3 2 q11EdgeS002G030082P03AtanH4 q11EdgeS002G030082P03AtanH3 q11EdgeS002G030082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0da05b31c246de10 : q11EdgeS002G030082P03AtanH2 = N3.frac (1214024878368903203262741440468785296037065916677424704563665510838635304413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanH2_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 2 4 = q11EdgeS002G030082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH2 = N3.frac (1214024878368903203262741440468785296037065916677424704563665510838635304413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0da05b31c246de10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P03AtanH3 = N3.frac (143351228824026913425580008589906016235346548474799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36842c5f4e2be539
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14510008191536316409129 : Int) * (143351228824026913425580008589906016235346548474799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2080027504503427427696745509211447086276084771475846682921517331430040071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH3) = N3.frac (-2080027504503427427696745509211447086276084771475846682921517331430040071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2080027504503427427696745509211447086276084771475846682921517331430040071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214024878368903203262741440468785296037065916677424704563665510838635304413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH3)) = N3.frac (1214024878368903203262741440468785296037065916677424704563665510838635304413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214024878368903203262741440468785296037065916677424704563665510838635304413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214024878368903203262741440468785296037065916677424704563665510838635304413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH3)) = q11EdgeS002G030082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P03AtanDown ^ 2) 2 3 q11EdgeS002G030082P03AtanH3 q11EdgeS002G030082P03AtanH2 q11EdgeS002G030082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f4ee2be5ef0bca7b : q11EdgeS002G030082P03AtanH1 = N3.frac (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanH1_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 1 5 = q11EdgeS002G030082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH1 = N3.frac (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4ee2be5ef0bca7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P03AtanH2 = N3.frac (1214024878368903203262741440468785296037065916677424704563665510838635304413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0da05b31c246de10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14510008191536316409129 : Int) * (1214024878368903203262741440468785296037065916677424704563665510838635304413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17615510929861665662388597378869272611386786142979430394522052775423656331833248762704585967186277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH2) = N3.frac (-17615510929861665662388597378869272611386786142979430394522052775423656331833248762704585967186277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17615510929861665662388597378869272611386786142979430394522052775423656331833248762704585967186277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH2)) = N3.frac (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH2)) = q11EdgeS002G030082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P03AtanDown ^ 2) 1 4 q11EdgeS002G030082P03AtanH2 q11EdgeS002G030082P03AtanH1 q11EdgeS002G030082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1b84be44d60fb5b5 : q11EdgeS002G030082P03AtanH0 = N3.frac (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanH0_exact : hsum (-q11EdgeS002G030082P03AtanDown ^ 2) 0 6 = q11EdgeS002G030082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge8 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (-14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P03AtanH0 = N3.frac (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b84be44d60fb5b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P03AtanH1 = N3.frac (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4ee2be5ef0bca7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14510008191536316409129 : Int) * (2449449515558789479503861473246963419754736937178954518894311004259240126944806586513816624444559003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35541532535512697258172915182484340516339863291002960958008753477946814790675888864727414141417039969479683421630928338387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH1) = N3.frac (-35541532535512697258172915182484340516339863291002960958008753477946814790675888864727414141417039969479683421630928338387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35541532535512697258172915182484340516339863291002960958008753477946814790675888864727414141417039969479683421630928338387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH1)) = N3.frac (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P03AtanDown ^ 2)) * q11EdgeS002G030082P03AtanH1)) = q11EdgeS002G030082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P03AtanDown ^ 2) 0 5 q11EdgeS002G030082P03AtanH1 q11EdgeS002G030082P03AtanH0 q11EdgeS002G030082P03AtanH1_exact hBridge33
theorem q11EdgeS002G030082P03AtanP0_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ad4b61180841882 : q11EdgeS002G030082P03AtanP1 = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanP1_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP1 = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ad4b61180841882
  have hBridge2 : q11EdgeS002G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge10 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14510008191536316409129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03AtanP0 * (q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14510008191536316409129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14510008191536316409129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P03AtanP0 * (q11EdgeS002G030082P03AtanDown ^ 2)) = q11EdgeS002G030082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03AtanDown ^ 2) 0 q11EdgeS002G030082P03AtanP0 q11EdgeS002G030082P03AtanP1 q11EdgeS002G030082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ac91e58ad6a6f95 : q11EdgeS002G030082P03AtanP2 = N3.frac (210540337718451003460146629641979024914538641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanP2_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP2 = N3.frac (210540337718451003460146629641979024914538641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ac91e58ad6a6f95
  have hBridge2 : q11EdgeS002G030082P03AtanP1 = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ad4b61180841882
  have hBridge3 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge10 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14510008191536316409129 : Int) * (14510008191536316409129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (210540337718451003460146629641979024914538641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03AtanP1 * (q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (210540337718451003460146629641979024914538641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210540337718451003460146629641979024914538641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (210540337718451003460146629641979024914538641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P03AtanP1 * (q11EdgeS002G030082P03AtanDown ^ 2)) = q11EdgeS002G030082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03AtanDown ^ 2) 1 q11EdgeS002G030082P03AtanP1 q11EdgeS002G030082P03AtanP2 q11EdgeS002G030082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c691ff35f794a8d8 : q11EdgeS002G030082P03AtanP3 = N3.frac (3054942024943546549940863536950031643429546817415310621046835653689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanP3_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP3 = N3.frac (3054942024943546549940863536950031643429546817415310621046835653689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c691ff35f794a8d8
  have hBridge2 : q11EdgeS002G030082P03AtanP2 = N3.frac (210540337718451003460146629641979024914538641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ac91e58ad6a6f95
  have hBridge3 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge10 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210540337718451003460146629641979024914538641 : Int) * (14510008191536316409129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3054942024943546549940863536950031643429546817415310621046835653689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03AtanP2 * (q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (3054942024943546549940863536950031643429546817415310621046835653689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3054942024943546549940863536950031643429546817415310621046835653689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3054942024943546549940863536950031643429546817415310621046835653689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P03AtanP2 * (q11EdgeS002G030082P03AtanDown ^ 2)) = q11EdgeS002G030082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03AtanDown ^ 2) 2 q11EdgeS002G030082P03AtanP2 q11EdgeS002G030082P03AtanP3 q11EdgeS002G030082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_617e72174f44b51c : q11EdgeS002G030082P03AtanP4 = N3.frac (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanP4_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP4 = N3.frac (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_617e72174f44b51c
  have hBridge2 : q11EdgeS002G030082P03AtanP3 = N3.frac (3054942024943546549940863536950031643429546817415310621046835653689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c691ff35f794a8d8
  have hBridge3 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge10 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3054942024943546549940863536950031643429546817415310621046835653689 : Int) * (14510008191536316409129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03AtanP3 * (q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P03AtanP3 * (q11EdgeS002G030082P03AtanDown ^ 2)) = q11EdgeS002G030082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03AtanDown ^ 2) 3 q11EdgeS002G030082P03AtanP3 q11EdgeS002G030082P03AtanP4 q11EdgeS002G030082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b5649865ad1b8a9 : q11EdgeS002G030082P03AtanP5 = N3.frac (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanP5_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP5 = N3.frac (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b5649865ad1b8a9
  have hBridge2 : q11EdgeS002G030082P03AtanP4 = N3.frac (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_617e72174f44b51c
  have hBridge3 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge10 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44327233806599402289146719321364530903310366831821195635814851923004203155313693882126881 : Int) * (14510008191536316409129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03AtanP4 * (q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P03AtanP4 * (q11EdgeS002G030082P03AtanDown ^ 2)) = q11EdgeS002G030082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03AtanDown ^ 2) 4 q11EdgeS002G030082P03AtanP4 q11EdgeS002G030082P03AtanP5 q11EdgeS002G030082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5645e811d8700d13 : q11EdgeS002G030082P03AtanP6 = N3.frac (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanP6_exact : (q11EdgeS002G030082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P03AtanP6 = N3.frac (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5645e811d8700d13
  have hBridge2 : q11EdgeS002G030082P03AtanP5 = N3.frac (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b5649865ad1b8a9
  have hBridge3 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120457495373 : Int) * (120457495373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14510008191536316409129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P03AtanDown ^ 2) = (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanDown) := pow_two q11EdgeS002G030082P03AtanDown
  have hBridge10 : (q11EdgeS002G030082P03AtanDown ^ 2) = N3.frac (14510008191536316409129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (643188525641902859933000052852090175779771120731429234761329042257034716520262218030359483589705295611084696649 : Int) * (14510008191536316409129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P03AtanP5 * (q11EdgeS002G030082P03AtanDown ^ 2)) = N3.frac (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P03AtanP5 * (q11EdgeS002G030082P03AtanDown ^ 2)) = q11EdgeS002G030082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P03AtanDown ^ 2) 5 q11EdgeS002G030082P03AtanP5 q11EdgeS002G030082P03AtanP6 q11EdgeS002G030082P03AtanP5_exact hBridge19
def q11EdgeS002G030082P03AtanSeries : QI := ⟨((16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Rat) / (45045 * 2 ^ 520)), ((16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G030082P03AtanShifted : QI := ⟨((16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Rat) / (45045 * 2 ^ 520)), ((16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G030082P03AtanPositive : QI := ⟨((4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G030082P03AtanValue : QI := ⟨((803564907983 : Rat) / 549755813888), ((50222806749 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_cce64022dff65491 : q11EdgeS002G030082P03AtanSeries.lo = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02bf95b85bc7cad3 : q11EdgeS002G030082P03AtanSeries.hi = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanSeries_exact : atser q11EdgeS002G030082P03AtanRatio = q11EdgeS002G030082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P03AtanRatio q11EdgeS002G030082P03AtanDown q11EdgeS002G030082P03AtanUp q11EdgeS002G030082P03AtanH0 q11EdgeS002G030082P03AtanP6 q11EdgeS002G030082P03AtanSeries
    q11EdgeS002G030082P03AtanDown_exact q11EdgeS002G030082P03AtanUp_exact q11EdgeS002G030082P03AtanH0_exact q11EdgeS002G030082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03AtanDown = N3.frac (120457495373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P03AtanUp = N3.frac (60228747687) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G030082P03AtanH0 = N3.frac (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b84be44d60fb5b5
  have hBridge7 : q11EdgeS002G030082P03AtanP6 = N3.frac (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5645e811d8700d13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (120457495373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120457495373 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (120457495373 : Int) * (8911954295035625565899587015807951804036090708862256511000225916935397195497678850526993734974260545955924807463939136209453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1073511693258641343474510009539297232291284399287783553768148836991200290016578826569595306442261977988582266357023364364303801506360969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanH0) = N3.frac (1073511693258641343474510009539297232291284399287783553768148836991200290016578826569595306442261977988582266357023364364303801506360969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (120457495373 : Int) * (9332670775766176590919397559661163399908908991954593362511922388394927199375281361691981480504685199936756845665232640194475939308721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) = N3.frac (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) / (13 : Rat)) = N3.frac (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1073511693258641343474510009539297232291284399287783553768148836991200290016578826569595306442261977988582266357023364364303801506360969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanH0) - ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) / (13 : Rat))) = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1073511693258641343474510009539297232291284399287783553768148836991200290016578826569595306442261977988582266357023364364303801506360969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1124190146789586537230574245358832081692324353519848524190876402757417052015419803116584998639094807176203467629345835863194659279440088676047933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16871348047305583142536843843537244215413670925746164907095780967123390068664444093661549896308670380280006334049584394988298012976162611005000795820514911466917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanH0) + ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) / (13 : Rat))) = N3.frac (16871348047305583142536843843537244215413670925746164907095780967123390068664444093661549896308670380280006334049584394988298012976162611005000795820514911466917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60228747687 : Int) * 1099511627776 - (120457495373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G030082P03AtanUp - q11EdgeS002G030082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16871348047305583142536843843537244215413670925746164907095780967123390068664444093661549896308670380280006334049584394988298012976162611005000795820514911466917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanH0) + ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P03AtanUp - q11EdgeS002G030082P03AtanDown)) = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082P03AtanSeries.lo = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cce64022dff65491
  have hBridge52 : q11EdgeS002G030082P03AtanSeries.hi = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02bf95b85bc7cad3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanH0) - ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) / (13 : Rat))) = q11EdgeS002G030082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanH0) + ((q11EdgeS002G030082P03AtanDown * q11EdgeS002G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P03AtanUp - q11EdgeS002G030082P03AtanDown)) = q11EdgeS002G030082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c462c6a3d45c8ca : q11EdgeS002G030082P03AtanShifted.lo = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_471a04d888f25651 : q11EdgeS002G030082P03AtanShifted.hi = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanShifted_exact : atanS q11EdgeS002G030082P03AtanReduced = q11EdgeS002G030082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P03AtanReduced q11EdgeS002G030082P03AtanRatio q11EdgeS002G030082P03AtanIndex q11EdgeS002G030082P03AtanSeries q11EdgeS002G030082P03AtanShifted
    q11EdgeS002G030082P03AtanIndex_exact q11EdgeS002G030082P03AtanRatio_exact q11EdgeS002G030082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03AtanSeries.lo = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cce64022dff65491
  have hBridge5 : q11EdgeS002G030082P03AtanSeries.hi = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02bf95b85bc7cad3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082P03AtanSeries.lo) = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082P03AtanSeries.hi) = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082P03AtanShifted.lo = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c462c6a3d45c8ca
  have hBridge17 : q11EdgeS002G030082P03AtanShifted.hi = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_471a04d888f25651
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082P03AtanSeries.lo) = q11EdgeS002G030082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082P03AtanSeries.hi) = q11EdgeS002G030082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_78534a241b464b16 : q11EdgeS002G030082P03AtanPositive.lo = N3.frac (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7f61469a05b1732 : q11EdgeS002G030082P03AtanPositive.hi = N3.frac (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P03AtanPositive_exact : atanP q11EdgeS002G030082P03AtanMagnitude = q11EdgeS002G030082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P03AtanMagnitude q11EdgeS002G030082P03AtanReduced q11EdgeS002G030082P03AtanShifted q11EdgeS002G030082P03AtanPositive
    q11EdgeS002G030082P03AtanReduced_exact q11EdgeS002G030082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03AtanMagnitude = N3.frac (138734764362846202239) (15199150071875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15199150071875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15199150071874999999 rfl
  have hInt7 : (1 : Int) * 15199150071875000000 < (138734764362846202239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123535614290971202238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P03AtanShifted.lo = N3.frac (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c462c6a3d45c8ca
  have hBridge24 : q11EdgeS002G030082P03AtanShifted.hi = N3.frac (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_471a04d888f25651
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16871348047446202305985827713599828262629704101988610510432124592613840793910768963636686238666989568692501329890478799100661774304488065069474336632136752444837 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P03AtanShifted.hi) = N3.frac (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16871348047297792504819592008834236335893334219420037099325888416850747295193335193491083037073072446239437407035853304957626646333630672016194276005989899291227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P03AtanShifted.lo) = N3.frac (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P03AtanPositive.lo = N3.frac (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78534a241b464b16
  have hBridge46 : q11EdgeS002G030082P03AtanPositive.hi = N3.frac (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7f61469a05b1732
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P03AtanShifted.hi) = q11EdgeS002G030082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P03AtanShifted.lo) = q11EdgeS002G030082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P03AtanValue_exact : atanI q11EdgeS002G030082P03AtanArgument = q11EdgeS002G030082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P03AtanArgument q11EdgeS002G030082P03AtanMagnitude q11EdgeS002G030082P03AtanPositive q11EdgeS002G030082P03AtanValue
    q11EdgeS002G030082P03AtanMagnitude_exact q11EdgeS002G030082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03AtanArgument = N3.frac (138734764362846202239) (15199150071875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15199150071875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15199150071874999999 rfl
  have hInt7 : (0 : Int) * 15199150071875000000 ≤ (138734764362846202239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138734764362846202239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P03AtanPositive.lo = N3.frac (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78534a241b464b16
  have hBridge10 : q11EdgeS002G030082P03AtanPositive.hi = N3.frac (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7f61469a05b1732
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1607129815966 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2462414202509639832362267852786776058310663170162001425979208226848308663663029618517346675271946042445428116487848704685983838415220566385651661645942503360112748749737951232 rfl
  have hInt13 : (4310479169372095832489920192827721638891270929737591318382363659231506753096637882942591279287082314034126950551696191103789202194109961541490900257689374623435047758685061807 : Int) * 1099511627776 < ((1607129815966 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 486583396143994378332614745085208017921309649118195642866288966669498273517941687976991350904461012731805697242670163286219988006967584216092008859326335039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P03AtanPositive.lo) = N3.frac (1607129815966) 1099511627776 := root129_rdn_cert (1607129815966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1607129815968 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2625795733422026778888954143401164268060383239987298977385728382595021167229996672021647150444113123136411038513328877216131145223749580363938503347979937465878453218101428223 rfl
  have hInt17 : (4310479169374926524818169127216207551467274370333315935478043714058252386777608414147637650429169977009871496877162605464129624039306314141187735975839798506967638486699687249 : Int) * 1099511627776 ≤ (1607129815968 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 323201865231607431805928454470819808171589579292898091459768810922785769950974634472690875732293932040822775217189990756072681198438570237805167157288900934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G030082P03AtanPositive.hi) = N3.frac (1607129815968) 1099511627776 := root129_rup_cert (1607129815968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P03AtanValue.lo = N3.frac (803564907983) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G030082P03AtanValue.hi = N3.frac (50222806749) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607129815966 : Int) * 549755813888 = (803564907983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P03AtanPositive.lo) = q11EdgeS002G030082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607129815968 : Int) * 34359738368 = (50222806749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P03AtanPositive.hi) = q11EdgeS002G030082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P03 : EV := ⟨⟨((-517272067273 : Rat) / 1099511627776), ((-517272067265 : Rat) / 1099511627776)⟩, ⟨((1260101261663 : Rat) / 2199023255552), ((630050630835 : Rat) / 1099511627776)⟩, ⟨((803564907983 : Rat) / 549755813888), ((50222806749 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G030082P03AtU_exact : edge q11EdgeS002G030082P03U q11EdgeS002G030082Y = q11EdgeS002G030082P03 := by
  refine q11Edge082_exact q11EdgeS002G030082P03U q11EdgeS002G030082Y q11EdgeS002G030082P03LogArgument q11EdgeS002G030082P03AtanArgument q11EdgeS002G030082P03LogValue q11EdgeS002G030082P03AtanValue q11EdgeS002G030082P03
    q11EdgeS002G030082P03LogArgument_exact q11EdgeS002G030082P03AtanArgument_exact q11EdgeS002G030082P03LogValue_exact q11EdgeS002G030082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P03U = N3.frac (138734764362846202239) (78688868210982711250) := rfl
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
  have hInt17 : 0 < (78688868210982711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78688868210982711249 rfl
  have hInt18 : (0 : Int) * 78688868210982711250 ≤ (138734764362846202239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138734764362846202239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P03LogValue.lo = N3.frac (1260101261663) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082P03LogValue.hi = N3.frac (630050630835) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1260101261663 : Int) * (2199023255552 : Int) = (1260101261663 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) = N3.frac (1260101261663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (630050630835 : Int) * (1099511627776 : Int) = (630050630835 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) = N3.frac (630050630835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P03AtanValue.lo = N3.frac (803564907983) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G030082P03AtanValue.hi = N3.frac (50222806749) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1260101261663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938921993889 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) - (1 : Rat)) = N3.frac (-938921993889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138734764362846202239 : Int) * (-938921993889 : Int) * (173038651149017483694162575360000 : Int) = (-130261121577284136877293216117471 : Int) * 78688868210982711250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) - (1 : Rat))) = N3.frac (-130261121577284136877293216117471) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (803564907983 : Int) * (1081491569681359273088516096 : Int) = (305337590723151055281953125 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.lo) = N3.frac (305337590723151055281953125) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130261121577284136877293216117471 : Int) * 1081491569681359273088516096 + (305337590723151055281953125 : Int) * 173038651149017483694162575360000) * (173038651149017483694162575360000 : Int) = (-81407107061579968032180716117471 : Int) * 173038651149017483694162575360000 * 1081491569681359273088516096 := rfl
  have hBridge57 : ((q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.lo)) = N3.frac (-81407107061579968032180716117471) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((630050630835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-469460996941 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) - (1 : Rat)) = N3.frac (-469460996941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78688868210982711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138734764362846202239 : Int) * (-469460996941 : Int) * (86519325574508741847081287680000 : Int) = (-65130560788156496763376646350899 : Int) * 78688868210982711250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) - (1 : Rat))) = N3.frac (-65130560788156496763376646350899) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67593223105084954568032256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (50222806749 : Int) * (67593223105084954568032256 : Int) = (19083599420220689627109375 : Int) * 62951094568786169 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.hi) = N3.frac (19083599420220689627109375) (67593223105084954568032256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67593223105084954568032256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65130560788156496763376646350899 : Int) * 67593223105084954568032256 + (19083599420220689627109375 : Int) * 86519325574508741847081287680000) * (86519325574508741847081287680000 : Int) = (-40703553530274014040676646350899 : Int) * 86519325574508741847081287680000 * 67593223105084954568032256 := rfl
  have hBridge77 : ((q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.hi)) = N3.frac (-40703553530274014040676646350899) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173038651149017483694162575360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-517272067273 : Int) * 173038651149017483694162575360000 ≤ (-81407107061579968032180716117471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170855651842981509698954150805504 rfl
  have hInt80 : (-81407107061579968032180716117471 : Int) * 1099511627776 < ((-517272067273 : Int)+1) * 173038651149017483694162575360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182999306035973995208424554495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.lo))) = N3.frac (-517272067273) 1099511627776 := root129_rdn_cert (-517272067273 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86519325574508741847081287680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-517272067265 : Int)-1) * 86519325574508741847081287680000 < (-40703553530274014040676646350899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47107534450602420833207111909375 rfl
  have hInt84 : (-40703553530274014040676646350899 : Int) * 1099511627776 ≤ (-517272067265 : Int) * 86519325574508741847081287680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39411791123906321013874175770624 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.hi))) = N3.frac (-517272067265) 1099511627776 := root129_rup_cert (-517272067265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P03.g.lo = N3.frac (-517272067273) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-517272067273 : Int) * 1099511627776 = (-517272067273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.lo))) = q11EdgeS002G030082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P03.g.hi = N3.frac (-517272067265) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-517272067265 : Int) * 1099511627776 = (-517272067265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P03AtanValue.hi))) = q11EdgeS002G030082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P03.l.lo = N3.frac (1260101261663) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1260101261663 : Int) * 2199023255552 = (1260101261663 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.lo) = q11EdgeS002G030082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P03.l.hi = N3.frac (630050630835) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (630050630835 : Int) * 1099511627776 = (630050630835 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P03LogValue.hi) = q11EdgeS002G030082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P03.a.lo = N3.frac (803564907983) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (803564907983 : Int) * 549755813888 = (803564907983 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G030082P03AtanValue.lo = q11EdgeS002G030082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P03.a.hi = N3.frac (50222806749) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50222806749 : Int) * 34359738368 = (50222806749 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G030082P03AtanValue.hi = q11EdgeS002G030082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P03_exact : edge (q11EdgeS002G030082X - pinnedEdge 3) q11EdgeS002G030082Y = q11EdgeS002G030082P03 := by
  rw [q11EdgeS002G030082P03U_exact]
  exact q11EdgeS002G030082P03AtU_exact

end Li2Lean.P0.Q11Data
end
