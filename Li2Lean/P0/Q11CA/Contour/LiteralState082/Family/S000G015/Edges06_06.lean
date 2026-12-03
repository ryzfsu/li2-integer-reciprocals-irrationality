/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P06U : Rat := ((7031187117976391188329 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082P06LogArgument : Rat := ((49456123128807474136918210867632516745812241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082P06AtanArgument : Rat := ((7031187117976391188329 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082P06U_exact : q11EdgeS000G015082X - pinnedEdge 6 = q11EdgeS000G015082P06U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (32 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (7031187117976391188329 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 6) = N3.frac (7031187117976391188329) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P06U = N3.frac (7031187117976391188329) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031187117976391188329 : Int) * 5000706731023829605000 = (7031187117976391188329 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 6) = q11EdgeS000G015082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P06LogArgument_exact : q11EdgeS000G015082P06U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P06LogArgument := by
  have hBridge1 : q11EdgeS000G015082P06U = N3.frac (7031187117976391188329) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031187117976391188329 : Int) * (7031187117976391188329 : Int) * (25007067809707036093241710360074456025000000 : Int) = (49437592287997149979015710867632516745812241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082P06U * q11EdgeS000G015082P06U) = N3.frac (49437592287997149979015710867632516745812241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06U ^ 2) = (q11EdgeS000G015082P06U * q11EdgeS000G015082P06U) := pow_two q11EdgeS000G015082P06U
  have hBridge8 : (q11EdgeS000G015082P06U ^ 2) = N3.frac (49437592287997149979015710867632516745812241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49437592287997149979015710867632516745812241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (49456123128807474136918210867632516745812241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P06U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (49456123128807474136918210867632516745812241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P06LogArgument = N3.frac (49456123128807474136918210867632516745812241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49456123128807474136918210867632516745812241 : Int) * 25007067809707036093241710360074456025000000 = (49456123128807474136918210867632516745812241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P06U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P06AtanArgument_exact : q11EdgeS000G015082P06U / q11EdgeS000G015082Y = q11EdgeS000G015082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P06U = N3.frac (7031187117976391188329) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031187117976391188329 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (7031187117976391188329 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P06U / q11EdgeS000G015082Y) = N3.frac (7031187117976391188329) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P06AtanArgument = N3.frac (7031187117976391188329) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7031187117976391188329 : Int) * 136128030950000000000 = (7031187117976391188329 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P06U / q11EdgeS000G015082Y) = q11EdgeS000G015082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P06LogK : Int := 1
def q11EdgeS000G015082P06LogDown : Rat := ((67952766967 : Rat) / 68719476736)
def q11EdgeS000G015082P06LogUp : Rat := ((1087244271473 : Rat) / 1099511627776)
def q11EdgeS000G015082P06LogY : Rat := ((-766709769 : Rat) / 136672243703)
theorem q11EdgeS000G015082P06LogK_exact : logRed q11EdgeS000G015082P06LogArgument = q11EdgeS000G015082P06LogK := by
  have hBridge1 : q11EdgeS000G015082P06LogArgument = N3.frac (49456123128807474136918210867632516745812241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-240492069911390640089016732409316826058639 : Int) * 49456123128807474136918210867632516745812241 + (475617753810491607085238779323920551907390 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P06LogArgument.num = (49456123128807474136918210867632516745812241 : Int) ∧ q11EdgeS000G015082P06LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-240492069911390640089016732409316826058639) (475617753810491607085238779323920551907390) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49456123128807474136918210867632516745812241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49456123128807474136918210867632516745812241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49456123128807474136918210867632516745812241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50014135619414072186483420720148912050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49456123128807474136918210867632516745812241 : Int) * 1 * (50014135619414072186483420720148912050000000 : Int) = (49456123128807474136918210867632516745812241 : Int) * 25007067809707036093241710360074456025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P06LogArgument / pow2z (1 : Int)) = N3.frac (49456123128807474136918210867632516745812241) (50014135619414072186483420720148912050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50014135619414072186483420720148912050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50014135619414072186483420720148912049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49456123128807474136918210867632516745812241 : Int) * 3 ≤ (4 : Int) * 50014135619414072186483420720148912050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51688173091233866335179050277698097962563277 rfl
  have hBridge42 : (q11EdgeS000G015082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50014135619414072186483420720148912050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50014135619414072186483420720148912049999999 rfl
  have hInt45 : (2 : Int) * 50014135619414072186483420720148912050000000 ≤ (49456123128807474136918210867632516745812241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48340098147594278037787791162599726137436723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49456123128807474136918210867632516745812241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G015082P06LogDown_exact : rdn (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK) = q11EdgeS000G015082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogArgument = N3.frac (49456123128807474136918210867632516745812241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50014135619414072186483420720148912050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49456123128807474136918210867632516745812241 : Int) * 1 * (50014135619414072186483420720148912050000000 : Int) = (49456123128807474136918210867632516745812241 : Int) * 25007067809707036093241710360074456025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK) = N3.frac (49456123128807474136918210867632516745812241) (50014135619414072186483420720148912050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50014135619414072186483420720148912050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087244271472 : Int) * 50014135619414072186483420720148912050000000 ≤ (49456123128807474136918210867632516745812241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13729632099977840763468285419943495576406016 rfl
  have hInt18 : (49456123128807474136918210867632516745812241 : Int) * 1099511627776 < ((1087244271472 : Int)+1) * 50014135619414072186483420720148912050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36284503519436231423015135300205416473593983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK)) = N3.frac (1087244271472) 1099511627776 := root129_rdn_cert (1087244271472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P06LogDown = N3.frac (67952766967) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087244271472 : Int) * 68719476736 = (67952766967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK)) = q11EdgeS000G015082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P06LogUp_exact : rup (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK) = q11EdgeS000G015082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogArgument = N3.frac (49456123128807474136918210867632516745812241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50014135619414072186483420720148912050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49456123128807474136918210867632516745812241 : Int) * 1 * (50014135619414072186483420720148912050000000 : Int) = (49456123128807474136918210867632516745812241 : Int) * 25007067809707036093241710360074456025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK) = N3.frac (49456123128807474136918210867632516745812241) (50014135619414072186483420720148912050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50014135619414072186483420720148912050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087244271473 : Int)-1) * 50014135619414072186483420720148912050000000 < (49456123128807474136918210867632516745812241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13729632099977840763468285419943495576406015 rfl
  have hInt18 : (49456123128807474136918210867632516745812241 : Int) * 1099511627776 ≤ (1087244271473 : Int) * 50014135619414072186483420720148912050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36284503519436231423015135300205416473593984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK)) = N3.frac (1087244271473) 1099511627776 := root129_rup_cert (1087244271473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P06LogUp = N3.frac (1087244271473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087244271473 : Int) * 1099511627776 = (1087244271473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P06LogArgument / pow2z q11EdgeS000G015082P06LogK)) = q11EdgeS000G015082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P06LogY_exact : logCoordinate q11EdgeS000G015082P06LogDown = q11EdgeS000G015082P06LogY := by
  have hBridge1 : q11EdgeS000G015082P06LogDown = N3.frac (67952766967) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((67952766967 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-766709769 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P06LogDown - (1 : Rat)) = N3.frac (-766709769) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((67952766967 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136672243703 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P06LogDown + (1 : Rat)) = N3.frac (136672243703) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-766709769 : Int) * 68719476736 * (136672243703 : Int) = (-766709769 : Int) * 68719476736 * (136672243703 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P06LogDown - (1 : Rat)) / (q11EdgeS000G015082P06LogDown + (1 : Rat))) = N3.frac (-766709769) (136672243703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P06LogDown = ((q11EdgeS000G015082P06LogDown - (1 : Rat)) / (q11EdgeS000G015082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P06LogDown = N3.frac (-766709769) (136672243703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt23 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-766709769 : Int) * 136672243703 = (-766709769 : Int) * 136672243703 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P06LogDown = q11EdgeS000G015082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P06LogH0 : Rat := ((125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804 : Rat) / 125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695)
def q11EdgeS000G015082P06LogH1 : Rat := ((6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807 : Rat) / 20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565)
def q11EdgeS000G015082P06LogH2 : Rat := ((71694261007124366368778875900849699359484080849628399164560927594144 : Rat) / 358463247011290522163472324974725397297807649751307323537019856593095)
def q11EdgeS000G015082P06LogH3 : Rat := ((3838173583790477058000446069672856275681962135 : Rat) / 26866557458860438906456702983900620977381635437)
def q11EdgeS000G015082P06LogH4 : Rat := ((205477614781763374974548 : Rat) / 1849250917682410092068691)
def q11EdgeS000G015082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P06LogP1 : Rat := ((587843869880033361 : Rat) / 18679302198812223152209)
def q11EdgeS000G015082P06LogP2 : Rat := ((345560415355533593333086134472956321 : Rat) / 348916330634551154629307830959748324381579681)
def q11EdgeS000G015082P06LogP3 : Rat := ((203135571839948571818280197088159903027379663775824881 : Rat) / 6517513582023464039335860454085916314505593631841951337036724665329)
def q11EdgeS000G015082P06LogP4 : Rat := ((119412000660688897243649091706777454569515447252519047249193709573855041 : Rat) / 121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761)
def q11EdgeS000G015082P06LogP5 : Rat := ((70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801 : Rat) / 2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049)
def q11EdgeS000G015082P06LogP6 : Rat := ((41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161 : Rat) / 42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241)
theorem q11EdgeS000G015082P06LogH6_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 6 0 = q11EdgeS000G015082P06LogH6 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P06LogH5_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 5 1 = q11EdgeS000G015082P06LogH5 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587843869880033361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18679302198812223152209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH6)) = q11EdgeS000G015082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 5 0 q11EdgeS000G015082P06LogH6 q11EdgeS000G015082P06LogH5 q11EdgeS000G015082P06LogH6_exact hBridge32
theorem q11EdgeS000G015082P06LogH4_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 4 2 = q11EdgeS000G015082P06LogH4 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH4 = N3.frac (205477614781763374974548) (1849250917682410092068691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205472324186934454674299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587843869880033361 : Int) * (1 : Int) * (205472324186934454674299 : Int) = (587843869880033361 : Int) * 18679302198812223152209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH5) = N3.frac (587843869880033361) (205472324186934454674299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205472324186934454674299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1849250917682410092068691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205472324186934454674299 + (587843869880033361 : Int) * 9) * (1849250917682410092068691 : Int) = (205477614781763374974548 : Int) * 9 * 205472324186934454674299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH5)) = N3.frac (205477614781763374974548) (1849250917682410092068691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1849250917682410092068691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1849250917682410092068691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205477614781763374974548 : Int) * 1849250917682410092068691 = (205477614781763374974548 : Int) * 1849250917682410092068691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH5)) = q11EdgeS000G015082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 4 1 q11EdgeS000G015082P06LogH5 q11EdgeS000G015082P06LogH4 q11EdgeS000G015082P06LogH5_exact hBridge32
theorem q11EdgeS000G015082P06LogH3_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 3 3 = q11EdgeS000G015082P06LogH3 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH3 = N3.frac (3838173583790477058000446069672856275681962135) (26866557458860438906456702983900620977381635437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P06LogH4 = N3.frac (205477614781763374974548) (1849250917682410092068691) := rfl
  have hInt19 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1849250917682410092068691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3838079636980062700922386140557231568197376491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587843869880033361 : Int) * (205477614781763374974548 : Int) * (3838079636980062700922386140557231568197376491 : Int) = (13420972916336725437132730803529640655092 : Int) * 18679302198812223152209 * 1849250917682410092068691 := rfl
  have hBridge23 : ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH4) = N3.frac (13420972916336725437132730803529640655092) (3838079636980062700922386140557231568197376491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3838079636980062700922386140557231568197376491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26866557458860438906456702983900620977381635437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3838079636980062700922386140557231568197376491 + (13420972916336725437132730803529640655092 : Int) * 7) * (26866557458860438906456702983900620977381635437 : Int) = (3838173583790477058000446069672856275681962135 : Int) * 7 * 3838079636980062700922386140557231568197376491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH4)) = N3.frac (3838173583790477058000446069672856275681962135) (26866557458860438906456702983900620977381635437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26866557458860438906456702983900620977381635437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26866557458860438906456702983900620977381635437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3838173583790477058000446069672856275681962135 : Int) * 26866557458860438906456702983900620977381635437 = (3838173583790477058000446069672856275681962135 : Int) * 26866557458860438906456702983900620977381635437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH4)) = q11EdgeS000G015082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 3 2 q11EdgeS000G015082P06LogH4 q11EdgeS000G015082P06LogH3 q11EdgeS000G015082P06LogH4_exact hBridge32
theorem q11EdgeS000G015082P06LogH2_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 2 4 = q11EdgeS000G015082P06LogH2 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH2 = N3.frac (71694261007124366368778875900849699359484080849628399164560927594144) (358463247011290522163472324974725397297807649751307323537019856593095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P06LogH3 = N3.frac (3838173583790477058000446069672856275681962135) (26866557458860438906456702983900620977381635437) := rfl
  have hInt19 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26866557458860438906456702983900620977381635437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71692649402258104432694464994945079459561529950261464707403971318619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587843869880033361 : Int) * (3838173583790477058000446069672856275681962135 : Int) * (71692649402258104432694464994945079459561529950261464707403971318619 : Int) = (322320973252387216882181180923979984510179873386891431391255105 : Int) * 18679302198812223152209 * 26866557458860438906456702983900620977381635437 := rfl
  have hBridge23 : ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH3) = N3.frac (322320973252387216882181180923979984510179873386891431391255105) (71692649402258104432694464994945079459561529950261464707403971318619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71692649402258104432694464994945079459561529950261464707403971318619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358463247011290522163472324974725397297807649751307323537019856593095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71692649402258104432694464994945079459561529950261464707403971318619 + (322320973252387216882181180923979984510179873386891431391255105 : Int) * 5) * (358463247011290522163472324974725397297807649751307323537019856593095 : Int) = (71694261007124366368778875900849699359484080849628399164560927594144 : Int) * 5 * 71692649402258104432694464994945079459561529950261464707403971318619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH3)) = N3.frac (71694261007124366368778875900849699359484080849628399164560927594144) (358463247011290522163472324974725397297807649751307323537019856593095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358463247011290522163472324974725397297807649751307323537019856593095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358463247011290522163472324974725397297807649751307323537019856593095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71694261007124366368778875900849699359484080849628399164560927594144 : Int) * 358463247011290522163472324974725397297807649751307323537019856593095 = (71694261007124366368778875900849699359484080849628399164560927594144 : Int) * 358463247011290522163472324974725397297807649751307323537019856593095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH3)) = q11EdgeS000G015082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 2 3 q11EdgeS000G015082P06LogH3 q11EdgeS000G015082P06LogH2 q11EdgeS000G015082P06LogH3_exact hBridge32
theorem q11EdgeS000G015082P06LogH1_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 1 5 = q11EdgeS000G015082P06LogH1 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH1 = N3.frac (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807) (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P06LogH2 = N3.frac (71694261007124366368778875900849699359484080849628399164560927594144) (358463247011290522163472324974725397297807649751307323537019856593095) := rfl
  have hInt19 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358463247011290522163472324974725397297807649751307323537019856593095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6695843318091368129903300101337259478379267191028204261924512790870989512350678752363396855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587843869880033361 : Int) * (71694261007124366368778875900849699359484080849628399164560927594144 : Int) * (6695843318091368129903300101337259478379267191028204261924512790870989512350678752363396855 : Int) = (42145031838617165568907356295538187283792607613720688273266079081008615903088188237984 : Int) * 18679302198812223152209 * 358463247011290522163472324974725397297807649751307323537019856593095 := rfl
  have hBridge23 : ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH2) = N3.frac (42145031838617165568907356295538187283792607613720688273266079081008615903088188237984) (6695843318091368129903300101337259478379267191028204261924512790870989512350678752363396855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6695843318091368129903300101337259478379267191028204261924512790870989512350678752363396855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6695843318091368129903300101337259478379267191028204261924512790870989512350678752363396855 + (42145031838617165568907356295538187283792607613720688273266079081008615903088188237984 : Int) * 3) * (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 : Int) = (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807 : Int) * 3 * 6695843318091368129903300101337259478379267191028204261924512790870989512350678752363396855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH2)) = N3.frac (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807) (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807 : Int) * 20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 = (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807 : Int) * 20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH2)) = q11EdgeS000G015082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 1 4 q11EdgeS000G015082P06LogH2 q11EdgeS000G015082P06LogH1 q11EdgeS000G015082P06LogH2_exact hBridge32
theorem q11EdgeS000G015082P06LogH0_exact : hsum (q11EdgeS000G015082P06LogY ^ 2) 0 6 = q11EdgeS000G015082P06LogH0 := by
  have hBridge1 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt2 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge6 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge8 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P06LogH0 = N3.frac (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804) (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P06LogH1 = N3.frac (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807) (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565) := rfl
  have hInt19 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587843869880033361 : Int) * (6695969753186883981400006823406146092941118568851045423989332589108232538198388016928110807 : Int) * (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) = (1312061590771009908910566006321992722626261647643044125326043365582057687181993524931515480988987510621544109 : Int) * 18679302198812223152209 * 20087529954274104389709900304011778435137801573084612785773538372612968537052036257090190565 := rfl
  have hBridge23 : ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH1) = N3.frac (1312061590771009908910566006321992722626261647643044125326043365582057687181993524931515480988987510621544109) (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 + (1312061590771009908910566006321992722626261647643044125326043365582057687181993524931515480988987510621544109 : Int) * 1) * (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) = (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804 : Int) * 1 * 125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH1)) = N3.frac (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804) (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804 : Int) * 125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 = (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804 : Int) * 125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P06LogY ^ 2) * q11EdgeS000G015082P06LogH1)) = q11EdgeS000G015082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 0 5 q11EdgeS000G015082P06LogH1 q11EdgeS000G015082P06LogH0 q11EdgeS000G015082P06LogH1_exact hBridge32
theorem q11EdgeS000G015082P06LogP0_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P06LogP0 := by
  have hBridge1 : q11EdgeS000G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P06LogP1_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P06LogP1 := by
  have hBridge1 : q11EdgeS000G015082P06LogP1 = N3.frac (587843869880033361) (18679302198812223152209) := rfl
  have hBridge2 : q11EdgeS000G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt4 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge8 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge10 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (587843869880033361 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 1 * 18679302198812223152209 := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogP0 * (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (587843869880033361 : Int) * 18679302198812223152209 = (587843869880033361 : Int) * 18679302198812223152209 := rfl
  have hBridge19 : (q11EdgeS000G015082P06LogP0 * (q11EdgeS000G015082P06LogY ^ 2)) = q11EdgeS000G015082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 0 q11EdgeS000G015082P06LogP0 q11EdgeS000G015082P06LogP1 q11EdgeS000G015082P06LogP0_exact hBridge19
theorem q11EdgeS000G015082P06LogP2_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P06LogP2 := by
  have hBridge1 : q11EdgeS000G015082P06LogP2 = N3.frac (345560415355533593333086134472956321) (348916330634551154629307830959748324381579681) := rfl
  have hBridge2 : q11EdgeS000G015082P06LogP1 = N3.frac (587843869880033361) (18679302198812223152209) := rfl
  have hBridge3 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt4 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge8 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge10 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge9.trans hBridge8
  have hInt11 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (348916330634551154629307830959748324381579681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (587843869880033361 : Int) * (587843869880033361 : Int) * (348916330634551154629307830959748324381579681 : Int) = (345560415355533593333086134472956321 : Int) * 18679302198812223152209 * 18679302198812223152209 := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogP1 * (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (345560415355533593333086134472956321) (348916330634551154629307830959748324381579681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (348916330634551154629307830959748324381579681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (348916330634551154629307830959748324381579681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (345560415355533593333086134472956321 : Int) * 348916330634551154629307830959748324381579681 = (345560415355533593333086134472956321 : Int) * 348916330634551154629307830959748324381579681 := rfl
  have hBridge19 : (q11EdgeS000G015082P06LogP1 * (q11EdgeS000G015082P06LogY ^ 2)) = q11EdgeS000G015082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 1 q11EdgeS000G015082P06LogP1 q11EdgeS000G015082P06LogP2 q11EdgeS000G015082P06LogP1_exact hBridge19
theorem q11EdgeS000G015082P06LogP3_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P06LogP3 := by
  have hBridge1 : q11EdgeS000G015082P06LogP3 = N3.frac (203135571839948571818280197088159903027379663775824881) (6517513582023464039335860454085916314505593631841951337036724665329) := rfl
  have hBridge2 : q11EdgeS000G015082P06LogP2 = N3.frac (345560415355533593333086134472956321) (348916330634551154629307830959748324381579681) := rfl
  have hBridge3 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt4 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge8 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge10 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge9.trans hBridge8
  have hInt11 : (348916330634551154629307830959748324381579681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6517513582023464039335860454085916314505593631841951337036724665329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345560415355533593333086134472956321 : Int) * (587843869880033361 : Int) * (6517513582023464039335860454085916314505593631841951337036724665329 : Int) = (203135571839948571818280197088159903027379663775824881 : Int) * 348916330634551154629307830959748324381579681 * 18679302198812223152209 := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogP2 * (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (203135571839948571818280197088159903027379663775824881) (6517513582023464039335860454085916314505593631841951337036724665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6517513582023464039335860454085916314505593631841951337036724665329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6517513582023464039335860454085916314505593631841951337036724665329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203135571839948571818280197088159903027379663775824881 : Int) * 6517513582023464039335860454085916314505593631841951337036724665329 = (203135571839948571818280197088159903027379663775824881 : Int) * 6517513582023464039335860454085916314505593631841951337036724665329 := rfl
  have hBridge19 : (q11EdgeS000G015082P06LogP2 * (q11EdgeS000G015082P06LogY ^ 2)) = q11EdgeS000G015082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 2 q11EdgeS000G015082P06LogP2 q11EdgeS000G015082P06LogP3 q11EdgeS000G015082P06LogP2_exact hBridge19
theorem q11EdgeS000G015082P06LogP4_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P06LogP4 := by
  have hBridge1 : q11EdgeS000G015082P06LogP4 = N3.frac (119412000660688897243649091706777454569515447252519047249193709573855041) (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761) := rfl
  have hBridge2 : q11EdgeS000G015082P06LogP3 = N3.frac (203135571839948571818280197088159903027379663775824881) (6517513582023464039335860454085916314505593631841951337036724665329) := rfl
  have hBridge3 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt4 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge8 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge10 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge9.trans hBridge8
  have hInt11 : (6517513582023464039335860454085916314505593631841951337036724665329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203135571839948571818280197088159903027379663775824881 : Int) * (587843869880033361 : Int) * (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 : Int) = (119412000660688897243649091706777454569515447252519047249193709573855041 : Int) * 6517513582023464039335860454085916314505593631841951337036724665329 * 18679302198812223152209 := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogP3 * (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (119412000660688897243649091706777454569515447252519047249193709573855041) (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119412000660688897243649091706777454569515447252519047249193709573855041 : Int) * 121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 = (119412000660688897243649091706777454569515447252519047249193709573855041 : Int) * 121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 := rfl
  have hBridge19 : (q11EdgeS000G015082P06LogP3 * (q11EdgeS000G015082P06LogY ^ 2)) = q11EdgeS000G015082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 3 q11EdgeS000G015082P06LogP3 q11EdgeS000G015082P06LogP4 q11EdgeS000G015082P06LogP3_exact hBridge19
theorem q11EdgeS000G015082P06LogP5_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P06LogP5 := by
  have hBridge1 : q11EdgeS000G015082P06LogP5 = N3.frac (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801) (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049) := rfl
  have hBridge2 : q11EdgeS000G015082P06LogP4 = N3.frac (119412000660688897243649091706777454569515447252519047249193709573855041) (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761) := rfl
  have hBridge3 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt4 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge8 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge10 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge9.trans hBridge8
  have hInt11 : (121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119412000660688897243649091706777454569515447252519047249193709573855041 : Int) * (587843869880033361 : Int) * (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 : Int) = (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801 : Int) * 121742605783479420543696365478859263243259403473240077489536596197654354770012340952061761 * 18679302198812223152209 := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogP4 * (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801) (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801 : Int) * 2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 = (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801 : Int) * 2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 := rfl
  have hBridge19 : (q11EdgeS000G015082P06LogP4 * (q11EdgeS000G015082P06LogY ^ 2)) = q11EdgeS000G015082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 4 q11EdgeS000G015082P06LogP4 q11EdgeS000G015082P06LogP5 q11EdgeS000G015082P06LogP4_exact hBridge19
theorem q11EdgeS000G015082P06LogP6_exact : (q11EdgeS000G015082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P06LogP6 := by
  have hBridge1 : q11EdgeS000G015082P06LogP6 = N3.frac (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161) (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241) := rfl
  have hBridge2 : q11EdgeS000G015082P06LogP5 = N3.frac (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801) (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049) := rfl
  have hBridge3 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hInt4 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge8 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge10 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge9.trans hBridge8
  have hInt11 : (2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70195612578496461846210388563960018495428279792021703918212390233583033322931158458022801 : Int) * (587843869880033361 : Int) * (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 : Int) = (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161 : Int) * 2274066923900476815277229163823748973026291584522781695092507282073466268878086488476108083672965541677071580049 * 18679302198812223152209 := rfl
  have hBridge15 : (q11EdgeS000G015082P06LogP5 * (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161) (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161 : Int) * 42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 = (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161 : Int) * 42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 := rfl
  have hBridge19 : (q11EdgeS000G015082P06LogP5 * (q11EdgeS000G015082P06LogY ^ 2)) = q11EdgeS000G015082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06LogY ^ 2) 5 q11EdgeS000G015082P06LogP5 q11EdgeS000G015082P06LogP6 q11EdgeS000G015082P06LogP5_exact hBridge19
def q11EdgeS000G015082P06LogPositive : QI := ⟨((374893540567 : Rat) / 549755813888), ((46861692571 : Rat) / 68719476736)⟩
theorem q11EdgeS000G015082P06LogPositive_exact : logPos q11EdgeS000G015082P06LogArgument q11EdgeS000G015082P06LogK = q11EdgeS000G015082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P06LogArgument q11EdgeS000G015082P06LogK q11EdgeS000G015082P06LogDown q11EdgeS000G015082P06LogUp q11EdgeS000G015082P06LogY q11EdgeS000G015082P06LogH0 q11EdgeS000G015082P06LogP6 q11EdgeS000G015082P06LogPositive
    q11EdgeS000G015082P06LogDown_exact q11EdgeS000G015082P06LogUp_exact q11EdgeS000G015082P06LogY_exact q11EdgeS000G015082P06LogH0_exact q11EdgeS000G015082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06LogDown = N3.frac (67952766967) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G015082P06LogUp = N3.frac (1087244271473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P06LogY = N3.frac (-766709769) (136672243703) := rfl
  have hBridge7 : q11EdgeS000G015082P06LogH0 = N3.frac (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804) (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695) := rfl
  have hBridge8 : q11EdgeS000G015082P06LogP6 = N3.frac (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161) (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (67952766967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67952766966 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136672243703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136672243702 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-766709769 : Int) * 1 < (0 : Int) * 136672243703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766709768 rfl
  have hBridge16 : q11EdgeS000G015082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082P06LogY) = N3.frac (766709769) (136672243703) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-766709769) (136672243703))
  have hInt18 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-766709769 : Int) * (125074992876116995850156514576312515509168663410400636274213226557406226845981938859710876117494093779749558446804 : Int) * (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) = (-95896218895724307505247459904649701637843623305427024035255043590573593424244410921301049234831513500736120834601093628276 : Int) * 136672243703 * 125073680814526224840247604010306193516446037148752993230087900514040644788294756866185944602013104792238936902695 := rfl
  have hBridge22 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0) = N3.frac (-95896218895724307505247459904649701637843623305427024035255043590573593424244410921301049234831513500736120834601093628276) (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-95896218895724307505247459904649701637843623305427024035255043590573593424244410921301049234831513500736120834601093628276 : Int) * (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) = (-191792437791448615010494919809299403275687246610854048070510087181147186848488821842602098469663027001472241669202187256552 : Int) * 1 * 17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) = N3.frac (-191792437791448615010494919809299403275687246610854048070510087181147186848488821842602098469663027001472241669202187256552) (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5805561284477096530233909596972367885974643907307197657174368547054246768779543892356160856349982447811760674668917993444531347697096360203366423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (766709769 : Int) * (41264060546742907199395315446560404594721817351110465963075672122738582930411430496370303179494451978664161 : Int) * (5805561284477096530233909596972367885974643907307197657174368547054246768779543892356160856349982447811760674668917993444531347697096360203366423 : Int) = (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * 136672243703 * 42477983291860325114120656099465248756110441765132639963230300192727105044236297828653060759432189416331826170348606890789527054678241 := rfl
  have hBridge32 : ((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) = N3.frac (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809) (5805561284477096530233909596972367885974643907307197657174368547054246768779543892356160856349982447811760674668917993444531347697096360203366423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (136672243703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-766709769 : Int) * (-766709769 : Int) * (18679302198812223152209 : Int) = (587843869880033361 : Int) * 136672243703 * 136672243703 := rfl
  have hBridge37 : (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) = N3.frac (587843869880033361) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082P06LogY ^ 2) = (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogY) := pow_two q11EdgeS000G015082P06LogY
  have hBridge39 : (q11EdgeS000G015082P06LogY ^ 2) = N3.frac (587843869880033361) (18679302198812223152209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18679302198812223152209 - (587843869880033361 : Int) * 1) * (18679302198812223152209 : Int) = (18678714354942343118848 : Int) * 1 * 18679302198812223152209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2)) = N3.frac (18678714354942343118848) (18679302198812223152209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5805561284477096530233909596972367885974643907307197657174368547054246768779543892356160856349982447811760674668917993444531347697096360203366423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18679302198812223152209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5805378581527277038368217325738585663399591308789574155935432910385217959131203192476886913198099872680106126809962395865119291653020196909613056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18678714354942343118848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * 18679302198812223152209 * (5805378581527277038368217325738585663399591308789574155935432910385217959131203192476886913198099872680106126809962395865119291653020196909613056 : Int) = (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * 5805561284477096530233909596972367885974643907307197657174368547054246768779543892356160856349982447811760674668917993444531347697096360203366423 * (18678714354942343118848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))) = N3.frac (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809) (5805378581527277038368217325738585663399591308789574155935432910385217959131203192476886913198099872680106126809962395865119291653020196909613056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5805378581527277038368217325738585663399591308789574155935432910385217959131203192476886913198099872680106126809962395865119291653020196909613056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * (2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 : Int) = (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * 1 * 5805378581527277038368217325738585663399591308789574155935432910385217959131203192476886913198099872680106126809962395865119291653020196909613056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2)))) = N3.frac (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809) (2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G015082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G015082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G015082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087244271473 : Int) * 68719476736 - (67952766967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G015082P06LogUp - q11EdgeS000G015082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087244271472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (67952766967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1087244271472 : Int) = (1 : Int) * 1099511627776 * (67952766967 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082P06LogUp - q11EdgeS000G015082P06LogDown) / q11EdgeS000G015082P06LogDown) = N3.frac (1) (1087244271472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-191792437791448615010494919809299403275687246610854048070510087181147186848488821842602098469663027001472241669202187256552 : Int) * 2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 - (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * 17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585) * (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) = (-1791218080472258793824903015809545466955924169248791952232061626305101650700212751142419565554274572939600504483361479176262473531200815690230543 : Int) * 17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 * 2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) = N3.frac (-1791218080472258793824903015809545466955924169248791952232061626305101650700212751142419565554274572939600504483361479176262473531200815690230543) (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1791218080472258793824903015809545466955924169248791952232061626305101650700212751142419565554274572939600504483361479176262473531200815690230543 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040) * (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 : Int) = (10382488375274441228916122809097224169817772972672271537112402865861890261464835119680088161631295705209824809447244448074335394789793619200994894315133554472993 : Int) * 159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogK : Rat) * L2.lo)) = N3.frac (10382488375274441228916122809097224169817772972672271537112402865861890261464835119680088161631295705209824809447244448074335394789793619200994894315133554472993) (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-191792437791448615010494919809299403275687246610854048070510087181147186848488821842602098469663027001472241669202187256552 : Int) * 2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 + (31637558329795268081236819245714459651365703200530097252032111102744638565963090950831630489210156813343191808888809 : Int) * 17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585) * (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) = (-1791218080472258793824903012329414050678444680312741835203471064654874298641902053418887344252364330683660499891882125363145224063449716712461553 : Int) * 17094100585114163743850892778158408203929991327642960353293282691166581977753077852212497980759592402564557167370771037479585 * 2902689290763638519184108662869292831699795654394787077967716455192608979565601596238443456599049936340053063404981197932559645826510098454806528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) = N3.frac (-1791218080472258793824903012329414050678444680312741835203471064654874298641902053418887344252364330683660499891882125363145224063449716712461553) (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087244271472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1791218080472258793824903012329414050678444680312741835203471064654874298641902053418887344252364330683660499891882125363145224063449716712461553 : Int) * 1087244271472 + (1 : Int) * 159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040) * (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) = (-1791218080325421587889703416916957039513258787626147012351890793690835788531815378053782406375175130544003526677272446237985504238892101027157233 : Int) * 159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 * 1087244271472 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogUp - q11EdgeS000G015082P06LogDown) / q11EdgeS000G015082P06LogDown)) = N3.frac (-1791218080325421587889703416916957039513258787626147012351890793690835788531815378053782406375175130544003526677272446237985504238892101027157233) (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1791218080325421587889703416916957039513258787626147012351890793690835788531815378053782406375175130544003526677272446237985504238892101027157233 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040) * (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 : Int) = (10382488375288444716130673543606176171961422203446240810262242228350253446532643440500346364475458410649269481833322021796886729912815954305876571038657462650847 : Int) * 159647910992000118555125976457811105743488760991713289288224405035593493876108087793114390112947746498702918487273965886290780520458055415014359040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogUp - q11EdgeS000G015082P06LogDown) / q11EdgeS000G015082P06LogDown)) + ((q11EdgeS000G015082P06LogK : Rat) * L2.hi)) = N3.frac (10382488375288444716130673543606176171961422203446240810262242228350253446532643440500346364475458410649269481833322021796886729912815954305876571038657462650847) (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749787081134 : Int) * 15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 ≤ (10382488375274441228916122809097224169817772972672271537112402865861890261464835119680088161631295705209824809447244448074335394789793619200994894315133554472993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1207863511129849027796277449405571022801938498620454396049988460744849661280004750290091920909808726094005761455368773741728407519148823161583189437299260653568 rfl
  have hInt115 : (10382488375274441228916122809097224169817772972672271537112402865861890261464835119680088161631295705209824809447244448074335394789793619200994894315133554472993 : Int) * 1099511627776 < ((749787081134 : Int)+1) * 15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14017347726968306809751594756119932683509169231454741802244117549271924885925737875243430695757723860833686507609912701925345845606810135942416810562700739346431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogK : Rat) * L2.lo))) = N3.frac (749787081134) 1099511627776 := root129_rdn_cert (749787081134 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749787081136 : Int)-1) * 15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 < (10382488375288444716130673543606176171961422203446240810262242228350253446532643440500346364475458410649269481833322021796886729912815954305876571038657462650847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379649294842775442722637164698074425548058618132706400254201922505938875913590250558298421758097271873504495881149578911023038366189922215565780922708915126271 rfl
  have hInt119 : (10382488375288444716130673543606176171961422203446240810262242228350253446532643440500346364475458410649269481833322021796886729912815954305876571038657462650847 : Int) * 1099511627776 ≤ (749787081136 : Int) * 15225211238098155837547872205525503706311107730075196198294106010016774547205742625533522616667532586927692269065281475667074253125958959104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13845561943255380394825235040827429280763049111942489798039904087510835671292152374975224194909435315054187773184131896756051214759769036888434219077291084873728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogUp - q11EdgeS000G015082P06LogDown) / q11EdgeS000G015082P06LogDown)) + ((q11EdgeS000G015082P06LogK : Rat) * L2.hi))) = N3.frac (749787081136) 1099511627776 := root129_rup_cert (749787081136 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082P06LogPositive.lo = N3.frac (374893540567) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G015082P06LogPositive.hi = N3.frac (46861692571) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749787081134 : Int) * 549755813888 = (374893540567 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogK : Rat) * L2.lo))) = q11EdgeS000G015082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749787081136 : Int) * 68719476736 = (46861692571 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082P06LogY * q11EdgeS000G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P06LogY) * q11EdgeS000G015082P06LogP6) / ((1 : Rat) - (q11EdgeS000G015082P06LogY ^ 2))))) + ((q11EdgeS000G015082P06LogUp - q11EdgeS000G015082P06LogDown) / q11EdgeS000G015082P06LogDown)) + ((q11EdgeS000G015082P06LogK : Rat) * L2.hi))) = q11EdgeS000G015082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082P06LogValue : QI := ⟨((374893540567 : Rat) / 549755813888), ((46861692571 : Rat) / 68719476736)⟩
theorem q11EdgeS000G015082P06LogValue_exact : logI q11EdgeS000G015082P06LogArgument = q11EdgeS000G015082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P06LogArgument q11EdgeS000G015082P06LogK q11EdgeS000G015082P06LogPositive q11EdgeS000G015082P06LogValue q11EdgeS000G015082P06LogK_exact q11EdgeS000G015082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06LogArgument = N3.frac (49456123128807474136918210867632516745812241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (49456123128807474136918210867632516745812241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49456123128807474136918210867632516745812240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P06LogPositive.lo = N3.frac (374893540567) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082P06LogPositive.hi = N3.frac (46861692571) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G015082P06LogValue.lo = N3.frac (374893540567) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082P06LogValue.hi = N3.frac (46861692571) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374893540567 : Int) * 549755813888 = (374893540567 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082P06LogPositive.lo = q11EdgeS000G015082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46861692571 : Int) * 68719476736 = (46861692571 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G015082P06LogPositive.hi = q11EdgeS000G015082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P06AtanMagnitude : Rat := ((7031187117976391188329 : Rat) / 136128030950000000000)
def q11EdgeS000G015082P06AtanReduced : Rat := ((136128030950000000000 : Rat) / 7031187117976391188329)
def q11EdgeS000G015082P06AtanRatio : Rat := ((136128030950000000000 : Rat) / 7031187117976391188329)
def q11EdgeS000G015082P06AtanDown : Rat := ((10643604727 : Rat) / 549755813888)
def q11EdgeS000G015082P06AtanUp : Rat := ((21287209455 : Rat) / 1099511627776)
def q11EdgeS000G015082P06AtanIndex : Nat := 0
theorem q11EdgeS000G015082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P06AtanArgument = q11EdgeS000G015082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P06AtanArgument = N3.frac (7031187117976391188329) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (7031187117976391188329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031187117976391188329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P06AtanMagnitude = N3.frac (7031187117976391188329) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031187117976391188329 : Int) * 136128030950000000000 = (7031187117976391188329 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P06AtanArgument = q11EdgeS000G015082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P06AtanMagnitude = q11EdgeS000G015082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P06AtanMagnitude = N3.frac (7031187117976391188329) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (7031187117976391188329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6895059087026391188328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (7031187117976391188329 : Int) = (136128030950000000000 : Int) * 1 * (7031187117976391188329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P06AtanMagnitude) = N3.frac (136128030950000000000) (7031187117976391188329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P06AtanReduced = N3.frac (136128030950000000000) (7031187117976391188329) := rfl
  have hInt14 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 7031187117976391188329 = (136128030950000000000 : Int) * 7031187117976391188329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P06AtanMagnitude) = q11EdgeS000G015082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P06AtanIndex_exact : atIdx q11EdgeS000G015082P06AtanReduced = q11EdgeS000G015082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P06AtanReduced = N3.frac (136128030950000000000) (7031187117976391188329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7031187117976391188329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7031187117976391188328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 7031187117976391188329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5942162870376391188328 rfl
  have hBridge13 : q11EdgeS000G015082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P06AtanIndex]
theorem q11EdgeS000G015082P06AtanRatio_exact : (q11EdgeS000G015082P06AtanReduced - (q11EdgeS000G015082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P06AtanReduced * ((q11EdgeS000G015082P06AtanIndex : Rat) / 4)) = q11EdgeS000G015082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P06AtanReduced = N3.frac (136128030950000000000) (7031187117976391188329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 7031187117976391188329) * (7031187117976391188329 : Int) = (136128030950000000000 : Int) * 7031187117976391188329 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P06AtanReduced - ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (7031187117976391188329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7031187117976391188329 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P06AtanReduced * ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P06AtanReduced * ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (7031187117976391188329 : Int) = (136128030950000000000 : Int) * 7031187117976391188329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P06AtanReduced - ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P06AtanReduced * ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (7031187117976391188329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P06AtanRatio = N3.frac (136128030950000000000) (7031187117976391188329) := rfl
  have hInt35 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7031187117976391188329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 7031187117976391188329 = (136128030950000000000 : Int) * 7031187117976391188329 := rfl
  have hBridge38 : ((q11EdgeS000G015082P06AtanReduced - ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P06AtanReduced * ((q11EdgeS000G015082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P06AtanDown_exact : rdn q11EdgeS000G015082P06AtanRatio = q11EdgeS000G015082P06AtanDown := by
  have hBridge1 : q11EdgeS000G015082P06AtanRatio = N3.frac (136128030950000000000) (7031187117976391188329) := rfl
  have hInt2 : 0 < (7031187117976391188329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21287209454 : Int) * 7031187117976391188329 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5146159814200616737634 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((21287209454 : Int)+1) * 7031187117976391188329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1885027303775774450694 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P06AtanRatio) = N3.frac (21287209454) 1099511627776 := root129_rdn_cert (21287209454 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21287209454 : Int) * 549755813888 = (10643604727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P06AtanRatio) = q11EdgeS000G015082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P06AtanUp_exact : rup q11EdgeS000G015082P06AtanRatio = q11EdgeS000G015082P06AtanUp := by
  have hBridge1 : q11EdgeS000G015082P06AtanRatio = N3.frac (136128030950000000000) (7031187117976391188329) := rfl
  have hInt2 : 0 < (7031187117976391188329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21287209455 : Int)-1) * 7031187117976391188329 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5146159814200616737633 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (21287209455 : Int) * 7031187117976391188329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1885027303775774450695 rfl
  have hBridge5 : (rup q11EdgeS000G015082P06AtanRatio) = N3.frac (21287209455) 1099511627776 := root129_rup_cert (21287209455 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P06AtanUp = N3.frac (21287209455) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21287209455 : Int) * 1099511627776 = (21287209455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P06AtanRatio) = q11EdgeS000G015082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P06AtanH0 : Rat := ((1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G015082P06AtanH1 : Rat := ((1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G015082P06AtanH2 : Rat := ((2732360014529140132829891493706988567803516850588214813352748889912265891 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G015082P06AtanH3 : Rat := ((9040405810399696693157086137137541833230135476895 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G015082P06AtanH4 : Rat := ((3323526427045968679741223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G015082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P06AtanP1 : Rat := ((113286321584616744529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G015082P06AtanP2 : Rat := ((12833790658173201707151313601686051431841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G015082P06AtanP3 : Rat := ((1453892935651459516742001136515938339953706340552344553147889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G015082P06AtanP4 : Rat := ((164706182657813741866406359418853689226968679260980515731890802106013086268649281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G015082P06AtanP5 : Rat := ((18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G015082P06AtanP6 : Rat := ((2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G015082P06AtanH6_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 6 0 = q11EdgeS000G015082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P06AtanH5_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 5 1 = q11EdgeS000G015082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-113286321584616744529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH6)) = q11EdgeS000G015082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P06AtanDown ^ 2) 5 0 q11EdgeS000G015082P06AtanH6 q11EdgeS000G015082P06AtanH5 q11EdgeS000G015082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8e6494584d5c0b1 : q11EdgeS000G015082P06AtanH4 = N3.frac (3323526427045968679741223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanH4_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 4 2 = q11EdgeS000G015082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH4 = N3.frac (3323526427045968679741223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8e6494584d5c0b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-113286321584616744529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-113286321584616744529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH5) = N3.frac (-113286321584616744529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-113286321584616744529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323526427045968679741223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH5)) = N3.frac (3323526427045968679741223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323526427045968679741223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323526427045968679741223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH5)) = q11EdgeS000G015082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P06AtanDown ^ 2) 4 1 q11EdgeS000G015082P06AtanH5 q11EdgeS000G015082P06AtanH4 q11EdgeS000G015082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f2730476cf45e41 : q11EdgeS000G015082P06AtanH3 = N3.frac (9040405810399696693157086137137541833230135476895) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanH3_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 3 3 = q11EdgeS000G015082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH3 = N3.frac (9040405810399696693157086137137541833230135476895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f2730476cf45e41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P06AtanH4 = N3.frac (3323526427045968679741223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8e6494584d5c0b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-113286321584616744529 : Int) * (3323526427045968679741223 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-376510083609301889744823613494192984421018967 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH4) = N3.frac (-376510083609301889744823613494192984421018967) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-376510083609301889744823613494192984421018967 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040405810399696693157086137137541833230135476895 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH4)) = N3.frac (9040405810399696693157086137137541833230135476895) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040405810399696693157086137137541833230135476895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040405810399696693157086137137541833230135476895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH4)) = q11EdgeS000G015082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P06AtanDown ^ 2) 3 2 q11EdgeS000G015082P06AtanH4 q11EdgeS000G015082P06AtanH3 q11EdgeS000G015082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a6e46f728fde3223 : q11EdgeS000G015082P06AtanH2 = N3.frac (2732360014529140132829891493706988567803516850588214813352748889912265891) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanH2_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 2 4 = q11EdgeS000G015082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH2 = N3.frac (2732360014529140132829891493706988567803516850588214813352748889912265891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6e46f728fde3223
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P06AtanH3 = N3.frac (9040405810399696693157086137137541833230135476895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f2730476cf45e41
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-113286321584616744529 : Int) * (9040405810399696693157086137137541833230135476895 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-146307759984625398854365550942702273424460478251652498322140542451065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH3) = N3.frac (-146307759984625398854365550942702273424460478251652498322140542451065) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-146307759984625398854365550942702273424460478251652498322140542451065 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732360014529140132829891493706988567803516850588214813352748889912265891 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH3)) = N3.frac (2732360014529140132829891493706988567803516850588214813352748889912265891) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732360014529140132829891493706988567803516850588214813352748889912265891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732360014529140132829891493706988567803516850588214813352748889912265891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH3)) = q11EdgeS000G015082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P06AtanDown ^ 2) 2 3 q11EdgeS000G015082P06AtanH3 q11EdgeS000G015082P06AtanH2 q11EdgeS000G015082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4aa416c6e47dedad : q11EdgeS000G015082P06AtanH1 = N3.frac (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanH1_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 1 5 = q11EdgeS000G015082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH1 = N3.frac (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4aa416c6e47dedad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P06AtanH2 = N3.frac (2732360014529140132829891493706988567803516850588214813352748889912265891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6e46f728fde3223
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-113286321584616744529 : Int) * (2732360014529140132829891493706988567803516850588214813352748889912265891 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-309539015290896249516986771411913188026808221590157747470511639891012031298904504622267560339 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH2) = N3.frac (-309539015290896249516986771411913188026808221590157747470511639891012031298904504622267560339) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-309539015290896249516986771411913188026808221590157747470511639891012031298904504622267560339 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH2)) = N3.frac (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH2)) = q11EdgeS000G015082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P06AtanDown ^ 2) 1 4 q11EdgeS000G015082P06AtanH2 q11EdgeS000G015082P06AtanH1 q11EdgeS000G015082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16a80e7ffa9cc8bb : q11EdgeS000G015082P06AtanH0 = N3.frac (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanH0_exact : hsum (-q11EdgeS000G015082P06AtanDown ^ 2) 0 6 = q11EdgeS000G015082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge8 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (-113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P06AtanH0 = N3.frac (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16a80e7ffa9cc8bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P06AtanH1 = N3.frac (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4aa416c6e47dedad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-113286321584616744529 : Int) * (1376400855230608180294149347283182223176997590953596197882458649651774045600754575002365015035501 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-155927389914996194489878453298585340270347230890216858357458720764952471903273222654545632556267190247637731982524029 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH1) = N3.frac (-155927389914996194489878453298585340270347230890216858357458720764952471903273222654545632556267190247637731982524029) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-155927389914996194489878453298585340270347230890216858357458720764952471903273222654545632556267190247637731982524029 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH1)) = N3.frac (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P06AtanDown ^ 2)) * q11EdgeS000G015082P06AtanH1)) = q11EdgeS000G015082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P06AtanDown ^ 2) 0 5 q11EdgeS000G015082P06AtanH1 q11EdgeS000G015082P06AtanH0 q11EdgeS000G015082P06AtanH1_exact hBridge33
theorem q11EdgeS000G015082P06AtanP0_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd40492dbd7262ff : q11EdgeS000G015082P06AtanP1 = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanP1_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP1 = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd40492dbd7262ff
  have hBridge2 : q11EdgeS000G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge10 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (113286321584616744529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06AtanP0 * (q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113286321584616744529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (113286321584616744529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P06AtanP0 * (q11EdgeS000G015082P06AtanDown ^ 2)) = q11EdgeS000G015082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06AtanDown ^ 2) 0 q11EdgeS000G015082P06AtanP0 q11EdgeS000G015082P06AtanP1 q11EdgeS000G015082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_474b6836fe912f70 : q11EdgeS000G015082P06AtanP2 = N3.frac (12833790658173201707151313601686051431841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanP2_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP2 = N3.frac (12833790658173201707151313601686051431841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_474b6836fe912f70
  have hBridge2 : q11EdgeS000G015082P06AtanP1 = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd40492dbd7262ff
  have hBridge3 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge10 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113286321584616744529 : Int) * (113286321584616744529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12833790658173201707151313601686051431841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06AtanP1 * (q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (12833790658173201707151313601686051431841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12833790658173201707151313601686051431841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12833790658173201707151313601686051431841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P06AtanP1 * (q11EdgeS000G015082P06AtanDown ^ 2)) = q11EdgeS000G015082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06AtanDown ^ 2) 1 q11EdgeS000G015082P06AtanP1 q11EdgeS000G015082P06AtanP2 q11EdgeS000G015082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5feaa86f5c700c8f : q11EdgeS000G015082P06AtanP3 = N3.frac (1453892935651459516742001136515938339953706340552344553147889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanP3_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP3 = N3.frac (1453892935651459516742001136515938339953706340552344553147889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5feaa86f5c700c8f
  have hBridge2 : q11EdgeS000G015082P06AtanP2 = N3.frac (12833790658173201707151313601686051431841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_474b6836fe912f70
  have hBridge3 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge10 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12833790658173201707151313601686051431841 : Int) * (113286321584616744529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1453892935651459516742001136515938339953706340552344553147889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06AtanP2 * (q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (1453892935651459516742001136515938339953706340552344553147889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1453892935651459516742001136515938339953706340552344553147889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1453892935651459516742001136515938339953706340552344553147889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P06AtanP2 * (q11EdgeS000G015082P06AtanDown ^ 2)) = q11EdgeS000G015082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06AtanDown ^ 2) 2 q11EdgeS000G015082P06AtanP2 q11EdgeS000G015082P06AtanP3 q11EdgeS000G015082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d4173fb6267c290 : q11EdgeS000G015082P06AtanP4 = N3.frac (164706182657813741866406359418853689226968679260980515731890802106013086268649281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanP4_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP4 = N3.frac (164706182657813741866406359418853689226968679260980515731890802106013086268649281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d4173fb6267c290
  have hBridge2 : q11EdgeS000G015082P06AtanP3 = N3.frac (1453892935651459516742001136515938339953706340552344553147889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5feaa86f5c700c8f
  have hBridge3 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge10 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1453892935651459516742001136515938339953706340552344553147889 : Int) * (113286321584616744529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (164706182657813741866406359418853689226968679260980515731890802106013086268649281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06AtanP3 * (q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (164706182657813741866406359418853689226968679260980515731890802106013086268649281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164706182657813741866406359418853689226968679260980515731890802106013086268649281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (164706182657813741866406359418853689226968679260980515731890802106013086268649281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P06AtanP3 * (q11EdgeS000G015082P06AtanDown ^ 2)) = q11EdgeS000G015082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06AtanDown ^ 2) 3 q11EdgeS000G015082P06AtanP3 q11EdgeS000G015082P06AtanP4 q11EdgeS000G015082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_74ed6f7307b24f7b : q11EdgeS000G015082P06AtanP5 = N3.frac (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanP5_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP5 = N3.frac (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_74ed6f7307b24f7b
  have hBridge2 : q11EdgeS000G015082P06AtanP4 = N3.frac (164706182657813741866406359418853689226968679260980515731890802106013086268649281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d4173fb6267c290
  have hBridge3 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge10 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164706182657813741866406359418853689226968679260980515731890802106013086268649281 : Int) * (113286321584616744529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06AtanP4 * (q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P06AtanP4 * (q11EdgeS000G015082P06AtanDown ^ 2)) = q11EdgeS000G015082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06AtanDown ^ 2) 4 q11EdgeS000G015082P06AtanP4 q11EdgeS000G015082P06AtanP5 q11EdgeS000G015082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd103e32c5f07b11 : q11EdgeS000G015082P06AtanP6 = N3.frac (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanP6_exact : (q11EdgeS000G015082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P06AtanP6 = N3.frac (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fd103e32c5f07b11
  have hBridge2 : q11EdgeS000G015082P06AtanP5 = N3.frac (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_74ed6f7307b24f7b
  have hBridge3 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10643604727 : Int) * (10643604727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113286321584616744529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P06AtanDown ^ 2) = (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanDown) := pow_two q11EdgeS000G015082P06AtanDown
  have hBridge10 : (q11EdgeS000G015082P06AtanDown ^ 2) = N3.frac (113286321584616744529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18658957575547713028498756503944070761473555796537389340549718028006745034166842313634975572276533649 : Int) * (113286321584616744529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P06AtanP5 * (q11EdgeS000G015082P06AtanDown ^ 2)) = N3.frac (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P06AtanP5 * (q11EdgeS000G015082P06AtanDown ^ 2)) = q11EdgeS000G015082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P06AtanDown ^ 2) 5 q11EdgeS000G015082P06AtanP5 q11EdgeS000G015082P06AtanP6 q11EdgeS000G015082P06AtanP5_exact hBridge19
def q11EdgeS000G015082P06AtanSeries : QI := ⟨((52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Rat) / (6435 * 2 ^ 507)), ((52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G015082P06AtanShifted : QI := ⟨((52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Rat) / (6435 * 2 ^ 507)), ((52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G015082P06AtanPositive : QI := ⟨((79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603 : Rat) / (122737884521484375 * 2 ^ 507)), ((79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G015082P06AtanValue : QI := ⟨((1705824275841 : Rat) / 1099511627776), ((1705824275843 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a6776f48e6435a1 : q11EdgeS000G015082P06AtanSeries.lo = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26a18c683ac34c7f : q11EdgeS000G015082P06AtanSeries.hi = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanSeries_exact : atser q11EdgeS000G015082P06AtanRatio = q11EdgeS000G015082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P06AtanRatio q11EdgeS000G015082P06AtanDown q11EdgeS000G015082P06AtanUp q11EdgeS000G015082P06AtanH0 q11EdgeS000G015082P06AtanP6 q11EdgeS000G015082P06AtanSeries
    q11EdgeS000G015082P06AtanDown_exact q11EdgeS000G015082P06AtanUp_exact q11EdgeS000G015082P06AtanH0_exact q11EdgeS000G015082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06AtanDown = N3.frac (10643604727) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082P06AtanUp = N3.frac (21287209455) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P06AtanH0 = N3.frac (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16a80e7ffa9cc8bb
  have hBridge7 : q11EdgeS000G015082P06AtanP6 = N3.frac (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fd103e32c5f07b11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10643604727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10643604727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (10643604727 : Int) * (1248099628911862105250510111919251100004655792857455133582244476325739513249128358946949409322197860310506337000937406851 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (13284279110053241369816500946385040050309504118865542296986393751490280674989101729917503475291603012030190936266632386990425784677 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanH0) = N3.frac (13284279110053241369816500946385040050309504118865542296986393751490280674989101729917503475291603012030190936266632386990425784677) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10643604727 : Int) * (2113804668337219003083818842238708193791455672242629642029019719881021392907985794627190748741043899224661176219105156321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) = N3.frac (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) / (13 : Rat)) = N3.frac (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((13284279110053241369816500946385040050309504118865542296986393751490280674989101729917503475291603012030190936266632386990425784677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanH0) - ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) / (13 : Rat))) = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((13284279110053241369816500946385040050309504118865542296986393751490280674989101729917503475291603012030190936266632386990425784677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (22498501359868691411257161806463581793812369645292615548810392161701855175143561879742818656030844144702115330179047629528269529367 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (52194051036109487253424129691637448735705059003117662219203737335108357463197809416077877293951378222597433827289952132738842039767805423825317672000748409 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanH0) + ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) / (13 : Rat))) = N3.frac (52194051036109487253424129691637448735705059003117662219203737335108357463197809416077877293951378222597433827289952132738842039767805423825317672000748409) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21287209455 : Int) * 549755813888 - (10643604727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G015082P06AtanUp - q11EdgeS000G015082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((52194051036109487253424129691637448735705059003117662219203737335108357463197809416077877293951378222597433827289952132738842039767805423825317672000748409 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanH0) + ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P06AtanUp - q11EdgeS000G015082P06AtanDown)) = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P06AtanSeries.lo = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a6776f48e6435a1
  have hBridge52 : q11EdgeS000G015082P06AtanSeries.hi = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26a18c683ac34c7f
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanH0) - ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) / (13 : Rat))) = q11EdgeS000G015082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanH0) + ((q11EdgeS000G015082P06AtanDown * q11EdgeS000G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P06AtanUp - q11EdgeS000G015082P06AtanDown)) = q11EdgeS000G015082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e82a49ab5ce0e561 : q11EdgeS000G015082P06AtanShifted.lo = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6e8341ddd577af7 : q11EdgeS000G015082P06AtanShifted.hi = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanShifted_exact : atanS q11EdgeS000G015082P06AtanReduced = q11EdgeS000G015082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P06AtanReduced q11EdgeS000G015082P06AtanRatio q11EdgeS000G015082P06AtanIndex q11EdgeS000G015082P06AtanSeries q11EdgeS000G015082P06AtanShifted
    q11EdgeS000G015082P06AtanIndex_exact q11EdgeS000G015082P06AtanRatio_exact q11EdgeS000G015082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06AtanSeries.lo = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a6776f48e6435a1
  have hBridge5 : q11EdgeS000G015082P06AtanSeries.hi = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26a18c683ac34c7f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P06AtanSeries.lo) = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P06AtanSeries.hi) = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P06AtanShifted.lo = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e82a49ab5ce0e561
  have hBridge17 : q11EdgeS000G015082P06AtanShifted.hi = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6e8341ddd577af7
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P06AtanSeries.lo) = q11EdgeS000G015082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P06AtanSeries.hi) = q11EdgeS000G015082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_77ca60e4d96728a9 : q11EdgeS000G015082P06AtanPositive.lo = N3.frac (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb25ee8e634b25a1 : q11EdgeS000G015082P06AtanPositive.hi = N3.frac (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P06AtanPositive_exact : atanP q11EdgeS000G015082P06AtanMagnitude = q11EdgeS000G015082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P06AtanMagnitude q11EdgeS000G015082P06AtanReduced q11EdgeS000G015082P06AtanShifted q11EdgeS000G015082P06AtanPositive
    q11EdgeS000G015082P06AtanReduced_exact q11EdgeS000G015082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06AtanMagnitude = N3.frac (7031187117976391188329) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (7031187117976391188329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6895059087026391188328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P06AtanShifted.lo = N3.frac (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e82a49ab5ce0e561
  have hBridge24 : q11EdgeS000G015082P06AtanShifted.hi = N3.frac (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6e8341ddd577af7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (52194051038561690857096420952494452907301619693729506585420667188108684005579311752418843085635236837491668548287692159809917676771248749447414854123060089 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P06AtanShifted.hi) = N3.frac (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (52194051036109487253401856175291178731207914412929263273227863089159517773804487127837792457327986096336488436820481597035586945590928166672084685166675079 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P06AtanShifted.lo) = N3.frac (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P06AtanPositive.lo = N3.frac (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77ca60e4d96728a9
  have hBridge46 : q11EdgeS000G015082P06AtanPositive.hi = N3.frac (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb25ee8e634b25a1
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P06AtanShifted.hi) = q11EdgeS000G015082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P06AtanShifted.lo) = q11EdgeS000G015082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P06AtanValue_exact : atanI q11EdgeS000G015082P06AtanArgument = q11EdgeS000G015082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P06AtanArgument q11EdgeS000G015082P06AtanMagnitude q11EdgeS000G015082P06AtanPositive q11EdgeS000G015082P06AtanValue
    q11EdgeS000G015082P06AtanMagnitude_exact q11EdgeS000G015082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06AtanArgument = N3.frac (7031187117976391188329) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (7031187117976391188329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031187117976391188329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P06AtanPositive.lo = N3.frac (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77ca60e4d96728a9
  have hBridge10 : q11EdgeS000G015082P06AtanPositive.hi = N3.frac (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb25ee8e634b25a1
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1705824275841 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49931919040711923103924541372404511175283159412448115745053258270135686987054097763397155542239233835927069757855911623015149186813662269441977975827175106028751896444928 rfl
  have hInt13 : (79784935692813067393618242800577024335911785300055257110591388996190177833876917520447005439367046770478670004270384967603476311959016911302187576712923616356606339746603 : Int) * 1099511627776 < ((1705824275841 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1494517877773606518963338752316193279096946950557553005740149819948836889567193156216719077187507500171455174665692519915302585336661227379723867526424893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P06AtanPositive.lo) = N3.frac (1705824275841) 1099511627776 := root129_rdn_cert (1705824275841 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1705824275843 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49931919323898859432269700198931071400679069935984505412556158773543116324424212181390422836578671552066724878952411183994161780148662871272813756165823887170034410192895 rfl
  have hInt17 : (79784935692859839465784222122185810820697933862071077187737572443100519559432009603327944313715120013199968978492610428487275720892489811296459627919797689628373540369621 : Int) * 1099511627776 ≤ (1705824275843 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1494517594586670190618179925789633053701036427021163338237249316541407552197078738223451782848069784031800053569192958936289992001660625548888087187776112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G015082P06AtanPositive.hi) = N3.frac (1705824275843) 1099511627776 := root129_rup_cert (1705824275843 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P06AtanValue.lo = N3.frac (1705824275841) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P06AtanValue.hi = N3.frac (1705824275843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705824275841 : Int) * 1099511627776 = (1705824275841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P06AtanPositive.lo) = q11EdgeS000G015082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705824275843 : Int) * 1099511627776 = (1705824275843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P06AtanPositive.hi) = q11EdgeS000G015082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P06 : EV := ⟨⟨((-486202763127 : Rat) / 549755813888), ((-972405526251 : Rat) / 1099511627776)⟩, ⟨((374893540567 : Rat) / 1099511627776), ((46861692571 : Rat) / 137438953472)⟩, ⟨((1705824275841 : Rat) / 1099511627776), ((1705824275843 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P06AtU_exact : edge q11EdgeS000G015082P06U q11EdgeS000G015082Y = q11EdgeS000G015082P06 := by
  refine q11Edge082_exact q11EdgeS000G015082P06U q11EdgeS000G015082Y q11EdgeS000G015082P06LogArgument q11EdgeS000G015082P06AtanArgument q11EdgeS000G015082P06LogValue q11EdgeS000G015082P06AtanValue q11EdgeS000G015082P06
    q11EdgeS000G015082P06LogArgument_exact q11EdgeS000G015082P06AtanArgument_exact q11EdgeS000G015082P06LogValue_exact q11EdgeS000G015082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P06U = N3.frac (7031187117976391188329) (5000706731023829605000) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (5000706731023829605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000706731023829604999 rfl
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (7031187117976391188329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031187117976391188329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P06LogValue.lo = N3.frac (374893540567) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082P06LogValue.hi = N3.frac (46861692571) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374893540567 : Int) * (1099511627776 : Int) = (374893540567 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) = N3.frac (374893540567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46861692571 : Int) * (137438953472 : Int) = (46861692571 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) = N3.frac (46861692571) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P06AtanValue.lo = N3.frac (1705824275841) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P06AtanValue.hi = N3.frac (1705824275843) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374893540567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724618087209 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724618087209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031187117976391188329 : Int) * (-724618087209 : Int) * (5498335197858410688038809108480000 : Int) = (-5094925360236614001707682464983761 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5094925360236614001707682464983761) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1705824275841 : Int) * (8591148746653766700060639232 : Int) = (362828905963976539498359375 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.lo) = N3.frac (362828905963976539498359375) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5094925360236614001707682464983761 : Int) * 8591148746653766700060639232 + (362828905963976539498359375 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (-4862714860419669016428732464983761 : Int) * 5498335197858410688038809108480000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.lo)) = N3.frac (-4862714860419669016428732464983761) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46861692571 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90577260901 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90577260901) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031187117976391188329 : Int) * (-90577260901 : Int) * (687291899732301336004851138560000 : Int) = (-636865670028697851823713259224429 : Int) * 5000706731023829605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636865670028697851823713259224429) (687291899732301336004851138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1705824275843 : Int) * (8591148746653766700060639232 : Int) = (362828905964401939595078125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.hi) = N3.frac (362828905964401939595078125) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636865670028697851823713259224429 : Int) * 8591148746653766700060639232 + (362828905964401939595078125 : Int) * 687291899732301336004851138560000) * (687291899732301336004851138560000 : Int) = (-607839357551545696656107009224429 : Int) * 687291899732301336004851138560000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.hi)) = N3.frac (-607839357551545696656107009224429) (687291899732301336004851138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-972405526254 : Int) * 5498335197858410688038809108480000 ≤ (-4862714860419669016428732464983761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824144141727875436230995517374464 rfl
  have hInt80 : (-4862714860419669016428732464983761 : Int) * 1099511627776 < ((-972405526254 : Int)+1) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1674191056130535251807813591105535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.lo))) = N3.frac (-972405526254) 1099511627776 := root129_rdn_cert (-972405526254 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687291899732301336004851138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-972405526251 : Int)-1) * 687291899732301336004851138560000 < (-607839357551545696656107009224429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107211805635808812763192382980095 rfl
  have hInt84 : (-607839357551545696656107009224429 : Int) * 1099511627776 ≤ (-972405526251 : Int) * 687291899732301336004851138560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580080094096492523241658755579904 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.hi))) = N3.frac (-972405526251) 1099511627776 := root129_rup_cert (-972405526251 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P06.g.lo = N3.frac (-486202763127) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-972405526254 : Int) * 549755813888 = (-486202763127 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.lo))) = q11EdgeS000G015082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P06.g.hi = N3.frac (-972405526251) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-972405526251 : Int) * 1099511627776 = (-972405526251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P06AtanValue.hi))) = q11EdgeS000G015082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P06.l.lo = N3.frac (374893540567) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374893540567 : Int) * 1099511627776 = (374893540567 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.lo) = q11EdgeS000G015082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P06.l.hi = N3.frac (46861692571) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46861692571 : Int) * 137438953472 = (46861692571 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P06LogValue.hi) = q11EdgeS000G015082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P06.a.lo = N3.frac (1705824275841) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705824275841 : Int) * 1099511627776 = (1705824275841 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P06AtanValue.lo = q11EdgeS000G015082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P06.a.hi = N3.frac (1705824275843) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705824275843 : Int) * 1099511627776 = (1705824275843 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P06AtanValue.hi = q11EdgeS000G015082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P06_exact : edge (q11EdgeS000G015082X - pinnedEdge 6) q11EdgeS000G015082Y = q11EdgeS000G015082P06 := by
  rw [q11EdgeS000G015082P06U_exact]
  exact q11EdgeS000G015082P06AtU_exact

end Li2Lean.P0.Q11Data
end
