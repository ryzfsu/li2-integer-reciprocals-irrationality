/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082P03U : Rat := ((2219499498081286654479 : Rat) / 1259353072650559011250)
def q11EdgeS002G032082P03LogArgument : Rat := ((4987488582341579020247243673280388330761441 : Rat) / 1585970161594404163093167147118577626562500)
def q11EdgeS002G032082P03AtanArgument : Rat := ((2219499498081286654479 : Rat) / 247609693587500000000)
theorem q11EdgeS002G032082P03U_exact : q11EdgeS002G032082X - pinnedEdge 3 = q11EdgeS002G032082P03U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (20 : Int) * 5037412290602236045000) * (1259353072650559011250 : Int) = (2219499498081286654479 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 3) = N3.frac (2219499498081286654479) (1259353072650559011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P03U = N3.frac (2219499498081286654479) (1259353072650559011250) := rfl
  have hInt9 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2219499498081286654479 : Int) * 1259353072650559011250 = (2219499498081286654479 : Int) * 1259353072650559011250 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 3) = q11EdgeS002G032082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P03LogArgument_exact : q11EdgeS002G032082P03U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P03LogArgument := by
  have hBridge1 : q11EdgeS002G032082P03U = N3.frac (2219499498081286654479) (1259353072650559011250) := rfl
  have hInt2 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219499498081286654479 : Int) * (2219499498081286654479 : Int) * (1585970161594404163093167147118577626562500 : Int) = (4926178021983083381627087423280388330761441 : Int) * 1259353072650559011250 * 1259353072650559011250 := rfl
  have hBridge6 : (q11EdgeS002G032082P03U * q11EdgeS002G032082P03U) = N3.frac (4926178021983083381627087423280388330761441) (1585970161594404163093167147118577626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03U ^ 2) = (q11EdgeS002G032082P03U * q11EdgeS002G032082P03U) := pow_two q11EdgeS002G032082P03U
  have hBridge8 : (q11EdgeS002G032082P03U ^ 2) = N3.frac (4926178021983083381627087423280388330761441) (1585970161594404163093167147118577626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4926178021983083381627087423280388330761441 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 1585970161594404163093167147118577626562500) * (1585970161594404163093167147118577626562500 : Int) = (4987488582341579020247243673280388330761441 : Int) * 1585970161594404163093167147118577626562500 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P03U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (4987488582341579020247243673280388330761441) (1585970161594404163093167147118577626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P03LogArgument = N3.frac (4987488582341579020247243673280388330761441) (1585970161594404163093167147118577626562500) := rfl
  have hInt23 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4987488582341579020247243673280388330761441 : Int) * 1585970161594404163093167147118577626562500 = (4987488582341579020247243673280388330761441 : Int) * 1585970161594404163093167147118577626562500 := rfl
  have hBridge26 : ((q11EdgeS002G032082P03U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P03AtanArgument_exact : q11EdgeS002G032082P03U / q11EdgeS002G032082Y = q11EdgeS002G032082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P03U = N3.frac (2219499498081286654479) (1259353072650559011250) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247609693587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2219499498081286654479 : Int) * 1007482458120447209 * (247609693587500000000 : Int) = (2219499498081286654479 : Int) * 1259353072650559011250 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P03U / q11EdgeS002G032082Y) = N3.frac (2219499498081286654479) (247609693587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P03AtanArgument = N3.frac (2219499498081286654479) (247609693587500000000) := rfl
  have hInt10 : (247609693587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (247609693587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2219499498081286654479 : Int) * 247609693587500000000 = (2219499498081286654479 : Int) * 247609693587500000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P03U / q11EdgeS002G032082Y) = q11EdgeS002G032082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P03LogK : Int := 2
def q11EdgeS002G032082P03LogDown : Rat := ((864423843285 : Rat) / 1099511627776)
def q11EdgeS002G032082P03LogUp : Rat := ((432211921643 : Rat) / 549755813888)
def q11EdgeS002G032082P03LogY : Rat := ((-235087784491 : Rat) / 1963935471061)
theorem q11EdgeS002G032082P03LogK_exact : logRed q11EdgeS002G032082P03LogArgument = q11EdgeS002G032082P03LogK := by
  have hBridge1 : q11EdgeS002G032082P03LogArgument = N3.frac (4987488582341579020247243673280388330761441) (1585970161594404163093167147118577626562500) := rfl
  have hInt2 : (1585970161594404163093167147118577626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-81388837446339842348908297497073680499339 : Int) * 4987488582341579020247243673280388330761441 + (255948004145040255622844600227489379345339 : Int) * 1585970161594404163093167147118577626562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P03LogArgument.num = (4987488582341579020247243673280388330761441 : Int) ∧ q11EdgeS002G032082P03LogArgument.den = (1585970161594404163093167147118577626562500 : Nat) := N3.canonical hInt2 (-81388837446339842348908297497073680499339) (255948004145040255622844600227489379345339) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4987488582341579020247243673280388330761441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4987488582341579020247243673280388330761441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4987488582341579020247243673280388330761441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1585970161594404163093167147118577626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1585970161594404163093167147118577626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1585970161594404163093167147118577626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3171940323188808326186334294237155253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4987488582341579020247243673280388330761441 : Int) * 1 * (3171940323188808326186334294237155253125000 : Int) = (4987488582341579020247243673280388330761441 : Int) * 1585970161594404163093167147118577626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P03LogArgument / pow2z (1 : Int)) = N3.frac (4987488582341579020247243673280388330761441) (3171940323188808326186334294237155253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3171940323188808326186334294237155253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171940323188808326186334294237155253124999 rfl
  have hInt41 : (4 : Int) * 3171940323188808326186334294237155253125000 < (4987488582341579020247243673280388330761441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274704454269503755996393842892543979784322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4987488582341579020247243673280388330761441 : Int) - (Nat.log2 1585970161594404163093167147118577626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G032082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G032082P03LogDown_exact : rdn (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK) = q11EdgeS002G032082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogArgument = N3.frac (4987488582341579020247243673280388330761441) (1585970161594404163093167147118577626562500) := rfl
  have hInt10 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4987488582341579020247243673280388330761441 : Int) * 1 * (6343880646377616652372668588474310506250000 : Int) = (4987488582341579020247243673280388330761441 : Int) * 1585970161594404163093167147118577626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK) = N3.frac (4987488582341579020247243673280388330761441) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6343880646377616652372668588474310506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864423843285 : Int) * 6343880646377616652372668588474310506250000 ≤ (4987488582341579020247243673280388330761441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534758155780157845277748909828474414135216 rfl
  have hInt18 : (4987488582341579020247243673280388330761441 : Int) * 1099511627776 < ((864423843285 : Int)+1) * 6343880646377616652372668588474310506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4809122490597458807094919678645836092114783 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK)) = N3.frac (864423843285) 1099511627776 := root129_rdn_cert (864423843285 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P03LogDown = N3.frac (864423843285) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864423843285 : Int) * 1099511627776 = (864423843285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK)) = q11EdgeS002G032082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P03LogUp_exact : rup (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK) = q11EdgeS002G032082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogArgument = N3.frac (4987488582341579020247243673280388330761441) (1585970161594404163093167147118577626562500) := rfl
  have hInt10 : (1585970161594404163093167147118577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4987488582341579020247243673280388330761441 : Int) * 1 * (6343880646377616652372668588474310506250000 : Int) = (4987488582341579020247243673280388330761441 : Int) * 1585970161594404163093167147118577626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK) = N3.frac (4987488582341579020247243673280388330761441) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6343880646377616652372668588474310506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864423843286 : Int)-1) * 6343880646377616652372668588474310506250000 < (4987488582341579020247243673280388330761441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534758155780157845277748909828474414135215 rfl
  have hInt18 : (4987488582341579020247243673280388330761441 : Int) * 1099511627776 ≤ (864423843286 : Int) * 6343880646377616652372668588474310506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4809122490597458807094919678645836092114784 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK)) = N3.frac (864423843286) 1099511627776 := root129_rup_cert (864423843286 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P03LogUp = N3.frac (432211921643) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864423843286 : Int) * 549755813888 = (432211921643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P03LogArgument / pow2z q11EdgeS002G032082P03LogK)) = q11EdgeS002G032082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P03LogY_exact : logCoordinate q11EdgeS002G032082P03LogDown = q11EdgeS002G032082P03LogY := by
  have hBridge1 : q11EdgeS002G032082P03LogDown = N3.frac (864423843285) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((864423843285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-235087784491 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P03LogDown - (1 : Rat)) = N3.frac (-235087784491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((864423843285 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1963935471061 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P03LogDown + (1 : Rat)) = N3.frac (1963935471061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-235087784491 : Int) * 1099511627776 * (1963935471061 : Int) = (-235087784491 : Int) * 1099511627776 * (1963935471061 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P03LogDown - (1 : Rat)) / (q11EdgeS002G032082P03LogDown + (1 : Rat))) = N3.frac (-235087784491) (1963935471061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P03LogDown = ((q11EdgeS002G032082P03LogDown - (1 : Rat)) / (q11EdgeS002G032082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P03LogDown = N3.frac (-235087784491) (1963935471061) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt23 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-235087784491 : Int) * 1963935471061 = (-235087784491 : Int) * 1963935471061 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P03LogDown = q11EdgeS002G032082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P03LogH0 : Rat := ((424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524 : Rat) / 422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495)
def q11EdgeS002G032082P03LogH1 : Rat := ((36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309 : Rat) / 109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095)
def q11EdgeS002G032082P03LogH2 : Rat := ((5739451537085308338894003748234571103928829260596389497949479448983316197024 : Rat) / 28403279239756835551165908173425839739185216824055901373404546363863540178695)
def q11EdgeS002G032082P03LogH3 : Rat := ((1489407013070206461787729261619604621520167260316479 : Rat) / 10309606539223985129874142874293923088041803170539813)
def q11EdgeS002G032082P03LogH4 : Rat := ((42924864277159493394284660 : Rat) / 381847210914667604878106379)
def q11EdgeS002G032082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P03LogP1 : Rat := ((55266266416886860129081 : Rat) / 3857042534491591968465721)
def q11EdgeS002G032082P03LogP2 : Rat := ((3054360203662316381391823911375945567981904561 : Rat) / 14876777112877323419731807899414030430074752049841)
def q11EdgeS002G032082P03LogP3 : Rat := ((168803084748738386318161436525198794674483270326050385115640682638441 : Rat) / 57380362100518859699325067017021898463000438028395760350312214876492000361)
def q11EdgeS002G032082P03LogP4 : Rat := ((9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721 : Rat) / 221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281)
def q11EdgeS002G032082P03LogP5 : Rat := ((515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401 : Rat) / 853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601)
def q11EdgeS002G032082P03LogP6 : Rat := ((28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481 : Rat) / 3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321)
theorem q11EdgeS002G032082P03LogH6_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 6 0 = q11EdgeS002G032082P03LogH6 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P03LogH5_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 5 1 = q11EdgeS002G032082P03LogH5 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55266266416886860129081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3857042534491591968465721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH6)) = q11EdgeS002G032082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 5 0 q11EdgeS002G032082P03LogH6 q11EdgeS002G032082P03LogH5 q11EdgeS002G032082P03LogH6_exact hBridge32
theorem q11EdgeS002G032082P03LogH4_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 4 2 = q11EdgeS002G032082P03LogH4 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH4 = N3.frac (42924864277159493394284660) (381847210914667604878106379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42427467879407511653122931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55266266416886860129081 : Int) * (1 : Int) * (42427467879407511653122931 : Int) = (55266266416886860129081 : Int) * 3857042534491591968465721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH5) = N3.frac (55266266416886860129081) (42427467879407511653122931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42427467879407511653122931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381847210914667604878106379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42427467879407511653122931 + (55266266416886860129081 : Int) * 9) * (381847210914667604878106379 : Int) = (42924864277159493394284660 : Int) * 9 * 42427467879407511653122931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH5)) = N3.frac (42924864277159493394284660) (381847210914667604878106379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381847210914667604878106379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381847210914667604878106379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42924864277159493394284660 : Int) * 381847210914667604878106379 = (42924864277159493394284660 : Int) * 381847210914667604878106379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH5)) = q11EdgeS002G032082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 4 1 q11EdgeS002G032082P03LogH5 q11EdgeS002G032082P03LogH4 q11EdgeS002G032082P03LogH5_exact hBridge32
theorem q11EdgeS002G032082P03LogH3_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 3 3 = q11EdgeS002G032082P03LogH3 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH3 = N3.frac (1489407013070206461787729261619604621520167260316479) (10309606539223985129874142874293923088041803170539813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P03LogH4 = N3.frac (42924864277159493394284660) (381847210914667604878106379) := rfl
  have hInt19 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381847210914667604878106379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1472800934174855018553448982041989012577400452934259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55266266416886860129081 : Int) * (42924864277159493394284660 : Int) * (1472800934174855018553448982041989012577400452934259 : Int) = (2372296985050206176325754225373658420395258197460 : Int) * 3857042534491591968465721 * 381847210914667604878106379 := rfl
  have hBridge23 : ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH4) = N3.frac (2372296985050206176325754225373658420395258197460) (1472800934174855018553448982041989012577400452934259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1472800934174855018553448982041989012577400452934259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10309606539223985129874142874293923088041803170539813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1472800934174855018553448982041989012577400452934259 + (2372296985050206176325754225373658420395258197460 : Int) * 7) * (10309606539223985129874142874293923088041803170539813 : Int) = (1489407013070206461787729261619604621520167260316479 : Int) * 7 * 1472800934174855018553448982041989012577400452934259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH4)) = N3.frac (1489407013070206461787729261619604621520167260316479) (10309606539223985129874142874293923088041803170539813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10309606539223985129874142874293923088041803170539813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10309606539223985129874142874293923088041803170539813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1489407013070206461787729261619604621520167260316479 : Int) * 10309606539223985129874142874293923088041803170539813 = (1489407013070206461787729261619604621520167260316479 : Int) * 10309606539223985129874142874293923088041803170539813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH4)) = q11EdgeS002G032082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 3 2 q11EdgeS002G032082P03LogH4 q11EdgeS002G032082P03LogH3 q11EdgeS002G032082P03LogH4_exact hBridge32
theorem q11EdgeS002G032082P03LogH2_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 2 4 = q11EdgeS002G032082P03LogH2 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH2 = N3.frac (5739451537085308338894003748234571103928829260596389497949479448983316197024) (28403279239756835551165908173425839739185216824055901373404546363863540178695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P03LogH3 = N3.frac (1489407013070206461787729261619604621520167260316479) (10309606539223985129874142874293923088041803170539813) := rfl
  have hInt19 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10309606539223985129874142874293923088041803170539813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5680655847951367110233181634685167947837043364811180274680909272772708035739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55266266416886860129081 : Int) * (1489407013070206461787729261619604621520167260316479 : Int) * (5680655847951367110233181634685167947837043364811180274680909272772708035739 : Int) = (11759137826788245732164422709880631218357179157041844653714035242121632257 : Int) * 3857042534491591968465721 * 10309606539223985129874142874293923088041803170539813 := rfl
  have hBridge23 : ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH3) = N3.frac (11759137826788245732164422709880631218357179157041844653714035242121632257) (5680655847951367110233181634685167947837043364811180274680909272772708035739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5680655847951367110233181634685167947837043364811180274680909272772708035739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28403279239756835551165908173425839739185216824055901373404546363863540178695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5680655847951367110233181634685167947837043364811180274680909272772708035739 + (11759137826788245732164422709880631218357179157041844653714035242121632257 : Int) * 5) * (28403279239756835551165908173425839739185216824055901373404546363863540178695 : Int) = (5739451537085308338894003748234571103928829260596389497949479448983316197024 : Int) * 5 * 5680655847951367110233181634685167947837043364811180274680909272772708035739 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH3)) = N3.frac (5739451537085308338894003748234571103928829260596389497949479448983316197024) (28403279239756835551165908173425839739185216824055901373404546363863540178695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28403279239756835551165908173425839739185216824055901373404546363863540178695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28403279239756835551165908173425839739185216824055901373404546363863540178695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5739451537085308338894003748234571103928829260596389497949479448983316197024 : Int) * 28403279239756835551165908173425839739185216824055901373404546363863540178695 = (5739451537085308338894003748234571103928829260596389497949479448983316197024 : Int) * 28403279239756835551165908173425839739185216824055901373404546363863540178695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH3)) = q11EdgeS002G032082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 2 3 q11EdgeS002G032082P03LogH3 q11EdgeS002G032082P03LogH2 q11EdgeS002G032082P03LogH3_exact hBridge32
theorem q11EdgeS002G032082P03LogH1_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 1 5 = q11EdgeS002G032082P03LogH1 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH1 = N3.frac (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309) (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P03LogH2 = N3.frac (5739451537085308338894003748234571103928829260596389497949479448983316197024) (28403279239756835551165908173425839739185216824055901373404546363863540178695) := rfl
  have hInt19 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28403279239756835551165908173425839739185216824055901373404546363863540178695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55266266416886860129081 : Int) * (5739451537085308338894003748234571103928829260596389497949479448983316197024 : Int) * (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) = (317198057735367445507856046346774618148162111774193347225670140713222861412838430902692142668054944 : Int) * 3857042534491591968465721 * 28403279239756835551165908173425839739185216824055901373404546363863540178695 := rfl
  have hBridge23 : ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH2) = N3.frac (317198057735367445507856046346774618148162111774193347225670140713222861412838430902692142668054944) (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 + (317198057735367445507856046346774618148162111774193347225670140713222861412838430902692142668054944 : Int) * 3) * (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) = (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309 : Int) * 3 * 109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH2)) = N3.frac (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309) (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309 : Int) * 109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 = (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309 : Int) * 109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH2)) = q11EdgeS002G032082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 1 4 q11EdgeS002G032082P03LogH2 q11EdgeS002G032082P03LogH1 q11EdgeS002G032082P03LogH2_exact hBridge32
theorem q11EdgeS002G032082P03LogH0_exact : hsum (q11EdgeS002G032082P03LogY ^ 2) 0 6 = q11EdgeS002G032082P03LogH0 := by
  have hBridge1 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt2 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge6 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge8 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P03LogH0 = N3.frac (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524) (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P03LogH1 = N3.frac (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309) (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095) := rfl
  have hInt19 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55266266416886860129081 : Int) * (36834750106663408275655806498516947642118521969864436332274930266406121958655117147618238315108726309 : Int) * (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) = (2035719112794311609835234857845949249461647156655632412729671103858735241882866648380181064322075713563469483510949240692029 : Int) * 3857042534491591968465721 * 109552656146784122490443851356510519071911079574270728955147780377078697291726836150146638517322014095 := rfl
  have hBridge23 : ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH1) = N3.frac (2035719112794311609835234857845949249461647156655632412729671103858735241882866648380181064322075713563469483510949240692029) (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 + (2035719112794311609835234857845949249461647156655632412729671103858735241882866648380181064322075713563469483510949240692029 : Int) * 1) * (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) = (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524 : Int) * 1 * 422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH1)) = N3.frac (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524) (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524 : Int) * 422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 = (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524 : Int) * 422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P03LogY ^ 2) * q11EdgeS002G032082P03LogH1)) = q11EdgeS002G032082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 0 5 q11EdgeS002G032082P03LogH1 q11EdgeS002G032082P03LogH0 q11EdgeS002G032082P03LogH1_exact hBridge32
theorem q11EdgeS002G032082P03LogP0_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P03LogP0 := by
  have hBridge1 : q11EdgeS002G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P03LogP1_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P03LogP1 := by
  have hBridge1 : q11EdgeS002G032082P03LogP1 = N3.frac (55266266416886860129081) (3857042534491591968465721) := rfl
  have hBridge2 : q11EdgeS002G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt4 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge8 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge10 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55266266416886860129081 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1 * 3857042534491591968465721 := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogP0 * (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55266266416886860129081 : Int) * 3857042534491591968465721 = (55266266416886860129081 : Int) * 3857042534491591968465721 := rfl
  have hBridge19 : (q11EdgeS002G032082P03LogP0 * (q11EdgeS002G032082P03LogY ^ 2)) = q11EdgeS002G032082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 0 q11EdgeS002G032082P03LogP0 q11EdgeS002G032082P03LogP1 q11EdgeS002G032082P03LogP0_exact hBridge19
theorem q11EdgeS002G032082P03LogP2_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P03LogP2 := by
  have hBridge1 : q11EdgeS002G032082P03LogP2 = N3.frac (3054360203662316381391823911375945567981904561) (14876777112877323419731807899414030430074752049841) := rfl
  have hBridge2 : q11EdgeS002G032082P03LogP1 = N3.frac (55266266416886860129081) (3857042534491591968465721) := rfl
  have hBridge3 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt4 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge8 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge10 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge9.trans hBridge8
  have hInt11 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14876777112877323419731807899414030430074752049841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55266266416886860129081 : Int) * (55266266416886860129081 : Int) * (14876777112877323419731807899414030430074752049841 : Int) = (3054360203662316381391823911375945567981904561 : Int) * 3857042534491591968465721 * 3857042534491591968465721 := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogP1 * (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (3054360203662316381391823911375945567981904561) (14876777112877323419731807899414030430074752049841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14876777112877323419731807899414030430074752049841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14876777112877323419731807899414030430074752049841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3054360203662316381391823911375945567981904561 : Int) * 14876777112877323419731807899414030430074752049841 = (3054360203662316381391823911375945567981904561 : Int) * 14876777112877323419731807899414030430074752049841 := rfl
  have hBridge19 : (q11EdgeS002G032082P03LogP1 * (q11EdgeS002G032082P03LogY ^ 2)) = q11EdgeS002G032082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 1 q11EdgeS002G032082P03LogP1 q11EdgeS002G032082P03LogP2 q11EdgeS002G032082P03LogP1_exact hBridge19
theorem q11EdgeS002G032082P03LogP3_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P03LogP3 := by
  have hBridge1 : q11EdgeS002G032082P03LogP3 = N3.frac (168803084748738386318161436525198794674483270326050385115640682638441) (57380362100518859699325067017021898463000438028395760350312214876492000361) := rfl
  have hBridge2 : q11EdgeS002G032082P03LogP2 = N3.frac (3054360203662316381391823911375945567981904561) (14876777112877323419731807899414030430074752049841) := rfl
  have hBridge3 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt4 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge8 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge10 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge9.trans hBridge8
  have hInt11 : (14876777112877323419731807899414030430074752049841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57380362100518859699325067017021898463000438028395760350312214876492000361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3054360203662316381391823911375945567981904561 : Int) * (55266266416886860129081 : Int) * (57380362100518859699325067017021898463000438028395760350312214876492000361 : Int) = (168803084748738386318161436525198794674483270326050385115640682638441 : Int) * 14876777112877323419731807899414030430074752049841 * 3857042534491591968465721 := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogP2 * (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (168803084748738386318161436525198794674483270326050385115640682638441) (57380362100518859699325067017021898463000438028395760350312214876492000361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57380362100518859699325067017021898463000438028395760350312214876492000361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57380362100518859699325067017021898463000438028395760350312214876492000361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168803084748738386318161436525198794674483270326050385115640682638441 : Int) * 57380362100518859699325067017021898463000438028395760350312214876492000361 = (168803084748738386318161436525198794674483270326050385115640682638441 : Int) * 57380362100518859699325067017021898463000438028395760350312214876492000361 := rfl
  have hBridge19 : (q11EdgeS002G032082P03LogP2 * (q11EdgeS002G032082P03LogY ^ 2)) = q11EdgeS002G032082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 2 q11EdgeS002G032082P03LogP2 q11EdgeS002G032082P03LogP3 q11EdgeS002G032082P03LogP2_exact hBridge19
theorem q11EdgeS002G032082P03LogP4_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P03LogP4 := by
  have hBridge1 : q11EdgeS002G032082P03LogP4 = N3.frac (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721) (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281) := rfl
  have hBridge2 : q11EdgeS002G032082P03LogP3 = N3.frac (168803084748738386318161436525198794674483270326050385115640682638441) (57380362100518859699325067017021898463000438028395760350312214876492000361) := rfl
  have hBridge3 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt4 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge8 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge10 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge9.trans hBridge8
  have hInt11 : (57380362100518859699325067017021898463000438028395760350312214876492000361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168803084748738386318161436525198794674483270326050385115640682638441 : Int) * (55266266416886860129081 : Int) * (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 : Int) = (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721 : Int) * 57380362100518859699325067017021898463000438028395760350312214876492000361 * 3857042534491591968465721 := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogP3 * (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721) (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721 : Int) * 221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 = (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721 : Int) * 221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 := rfl
  have hBridge19 : (q11EdgeS002G032082P03LogP3 * (q11EdgeS002G032082P03LogY ^ 2)) = q11EdgeS002G032082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 3 q11EdgeS002G032082P03LogP3 q11EdgeS002G032082P03LogP4 q11EdgeS002G032082P03LogP3_exact hBridge19
theorem q11EdgeS002G032082P03LogP5_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P03LogP5 := by
  have hBridge1 : q11EdgeS002G032082P03LogP5 = N3.frac (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401) (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601) := rfl
  have hBridge2 : q11EdgeS002G032082P03LogP4 = N3.frac (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721) (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281) := rfl
  have hBridge3 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt4 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge8 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge10 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge9.trans hBridge8
  have hInt11 : (221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9329116253716106803674976398040934179773408606128645617338734996724752965814198740912602721 : Int) * (55266266416886860129081 : Int) * (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 : Int) = (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401 : Int) * 221318497266230550485745154255576806205880968836910563545753091670866055134801689192215431348125281 * 3857042534491591968465721 := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogP4 * (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401) (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401 : Int) * 853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 = (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401 : Int) * 853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 := rfl
  have hBridge19 : (q11EdgeS002G032082P03LogP4 * (q11EdgeS002G032082P03LogY ^ 2)) = q11EdgeS002G032082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 4 q11EdgeS002G032082P03LogP4 q11EdgeS002G032082P03LogP5 q11EdgeS002G032082P03LogP4_exact hBridge19
theorem q11EdgeS002G032082P03LogP6_exact : (q11EdgeS002G032082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P03LogP6 := by
  have hBridge1 : q11EdgeS002G032082P03LogP6 = N3.frac (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481) (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321) := rfl
  have hBridge2 : q11EdgeS002G032082P03LogP5 = N3.frac (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401) (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601) := rfl
  have hBridge3 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hInt4 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge8 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge10 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge9.trans hBridge8
  have hInt11 : (853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515585424311983829887193775112478300746413849860928609072855924185297820281370214498337478826380856460885731829401 : Int) * (55266266416886860129081 : Int) * (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 : Int) = (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481 : Int) * 853634857625612350802734988768487822769692353868057677157172155297672148213376346783584098144036661646383616900223261992601 * 3857042534491591968465721 := rfl
  have hBridge15 : (q11EdgeS002G032082P03LogP5 * (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481) (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481 : Int) * 3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 = (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481 : Int) * 3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 := rfl
  have hBridge19 : (q11EdgeS002G032082P03LogP5 * (q11EdgeS002G032082P03LogY ^ 2)) = q11EdgeS002G032082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03LogY ^ 2) 5 q11EdgeS002G032082P03LogP5 q11EdgeS002G032082P03LogP6 q11EdgeS002G032082P03LogP5_exact hBridge19
def q11EdgeS002G032082P03LogPositive : QI := ⟨((1259750256169 : Rat) / 1099511627776), ((78734391011 : Rat) / 68719476736)⟩
theorem q11EdgeS002G032082P03LogPositive_exact : logPos q11EdgeS002G032082P03LogArgument q11EdgeS002G032082P03LogK = q11EdgeS002G032082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P03LogArgument q11EdgeS002G032082P03LogK q11EdgeS002G032082P03LogDown q11EdgeS002G032082P03LogUp q11EdgeS002G032082P03LogY q11EdgeS002G032082P03LogH0 q11EdgeS002G032082P03LogP6 q11EdgeS002G032082P03LogPositive
    q11EdgeS002G032082P03LogDown_exact q11EdgeS002G032082P03LogUp_exact q11EdgeS002G032082P03LogY_exact q11EdgeS002G032082P03LogH0_exact q11EdgeS002G032082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03LogDown = N3.frac (864423843285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P03LogUp = N3.frac (432211921643) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G032082P03LogY = N3.frac (-235087784491) (1963935471061) := rfl
  have hBridge7 : q11EdgeS002G032082P03LogH0 = N3.frac (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524) (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495) := rfl
  have hBridge8 : q11EdgeS002G032082P03LogP6 = N3.frac (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481) (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (864423843285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864423843284 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1963935471061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963935471060 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-235087784491 : Int) * 1 < (0 : Int) * 1963935471061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235087784490 rfl
  have hBridge16 : q11EdgeS002G032082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082P03LogY) = N3.frac (235087784491) (1963935471061) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-235087784491) (1963935471061))
  have hInt18 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-235087784491 : Int) * (424584973637472425257189054298247421520459362321344182605529887976206448607504158306254309645620223228523359849121463927029524 : Int) * (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) = (-99814740780603033870817165645310487069398186116723446689805361169409793725965404613287060723409549620378411864369508987359947287906312284 : Int) * 1963935471061 * 422549254524678113647353819440401472270997715164688550192800216872347713365621291657874128581298147514959890365610514686337495 := rfl
  have hBridge22 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0) = N3.frac (-99814740780603033870817165645310487069398186116723446689805361169409793725965404613287060723409549620378411864369508987359947287906312284) (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99814740780603033870817165645310487069398186116723446689805361169409793725965404613287060723409549620378411864369508987359947287906312284 : Int) * (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) = (-199629481561206067741634331290620974138796372233446893379610722338819587451930809226574121446819099240756823728739017974719894575812624568 : Int) * 1 * 829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) = N3.frac (-199629481561206067741634331290620974138796372233446893379610722338819587451930809226574121446819099240756823728739017974719894575812624568) (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6466269233285088883997568710132656992205732399309170370126133904183828845378374557044807280609486910638732556482638184975459282833818985867364253498999188140581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235087784491 : Int) * (28494481420689753999987282536971957552135391674100081183712279560149445878630583130649348822066067656381429969365775180654629721130910481 : Int) * (6466269233285088883997568710132656992205732399309170370126133904183828845378374557044807280609486910638732556482638184975459282833818985867364253498999188140581 : Int) = (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * 1963935471061 * 3292505954786661124853008157474550493823116461847315077061127984730563501447044327790206492285654284925997777399557096015241887739645204827224130321 := rfl
  have hBridge32 : ((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) = N3.frac (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171) (6466269233285088883997568710132656992205732399309170370126133904183828845378374557044807280609486910638732556482638184975459282833818985867364253498999188140581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1963935471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-235087784491 : Int) * (-235087784491 : Int) * (3857042534491591968465721 : Int) = (55266266416886860129081 : Int) * 1963935471061 * 1963935471061 := rfl
  have hBridge37 : (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) = N3.frac (55266266416886860129081) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082P03LogY ^ 2) = (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogY) := pow_two q11EdgeS002G032082P03LogY
  have hBridge39 : (q11EdgeS002G032082P03LogY ^ 2) = N3.frac (55266266416886860129081) (3857042534491591968465721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3857042534491591968465721 - (55266266416886860129081 : Int) * 1) * (3857042534491591968465721 : Int) = (3801776268074705108336640 : Int) * 1 * 3857042534491591968465721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2)) = N3.frac (3801776268074705108336640) (3857042534491591968465721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6466269233285088883997568710132656992205732399309170370126133904183828845378374557044807280609486910638732556482638184975459282833818985867364253498999188140581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3857042534491591968465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6373616234264646921887372836280398439817595421212858426556265743874611509542302423291226342581725542978636548077188930386663001581017207987473020838908830679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3801776268074705108336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * 3857042534491591968465721 * (6373616234264646921887372836280398439817595421212858426556265743874611509542302423291226342581725542978636548077188930386663001581017207987473020838908830679040 : Int) = (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * 6466269233285088883997568710132656992205732399309170370126133904183828845378374557044807280609486910638732556482638184975459282833818985867364253498999188140581 * (3801776268074705108336640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))) = N3.frac (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171) (6373616234264646921887372836280398439817595421212858426556265743874611509542302423291226342581725542978636548077188930386663001581017207987473020838908830679040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6373616234264646921887372836280398439817595421212858426556265743874611509542302423291226342581725542978636548077188930386663001581017207987473020838908830679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * (3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 : Int) = (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * 1 * 6373616234264646921887372836280398439817595421212858426556265743874611509542302423291226342581725542978636548077188930386663001581017207987473020838908830679040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2)))) = N3.frac (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171) (3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G032082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G032082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((432211921643 : Int) * 1099511627776 - (864423843285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G032082P03LogUp - q11EdgeS002G032082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864423843285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (864423843285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (864423843285 : Int) = (1 : Int) * 1099511627776 * (864423843285 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082P03LogUp - q11EdgeS002G032082P03LogDown) / q11EdgeS002G032082P03LogDown) = N3.frac (1) (864423843285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-199629481561206067741634331290620974138796372233446893379610722338819587451930809226574121446819099240756823728739017974719894575812624568 : Int) * 3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 - (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * 829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195) * (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 : Int) = (-25298220847136062576909958334711425242096321799038357553563666327756098796563790478976699353787027869467113300482048566925121690472971338826711816098461233908027 : Int) * 829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 * 3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) = N3.frac (-25298220847136062576909958334711425242096321799038357553563666327756098796563790478976699353787027869467113300482048566925121690472971338826711816098461233908027) (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25298220847136062576909958334711425242096321799038357553563666327756098796563790478976699353787027869467113300482048566925121690472971338826711816098461233908027 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160) * (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 : Int) = (11490913887373726099888870362610277519882909675266452368033639549426799573645070218746772504117948116456425074100321506243573790407639560325603153080485339517139370162596473269 : Int) * 105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogK : Rat) * L2.lo)) = N3.frac (11490913887373726099888870362610277519882909675266452368033639549426799573645070218746772504117948116456425074100321506243573790407639560325603153080485339517139370162596473269) (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-199629481561206067741634331290620974138796372233446893379610722338819587451930809226574121446819099240756823728739017974719894575812624568 : Int) * 3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 + (6698704507409916396920815493792391296726804854734715591682156556586757204468574669219754212771352418567223049532670087620892184182626911955941150171 : Int) * 829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195) * (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 : Int) = (-25298220846693948079420903852514651419506023973454388433151175098705076463829064503481773425618524091424204040856611845655965464689992454670658439909369117996741 : Int) * 829859469231398096775412716218822404859499827180417311016250236293857166553697657155038296365156660974679418829706201675366886903651732195 * 3186808117132323460943686418140199219908797710606429213278132871937305754771151211645613171290862771489318274038594465193331500790508603993736510419454415339520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) = N3.frac (-25298220846693948079420903852514651419506023973454388433151175098705076463829064503481773425618524091424204040856611845655965464689992454670658439909369117996741) (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864423843285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21032933573073334842228330359725314851398064890002432807635676954786217981489597996861046930519694291829500608654723470275987905217356786358660968768399141240832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25298220846693948079420903852514651419506023973454388433151175098705076463829064503481773425618524091424204040856611845655965464689992454670658439909369117996741 : Int) * 864423843285 + (1 : Int) * 105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160) * (21032933573073334842228330359725314851398064890002432807635676954786217981489597996861046930519694291829500608654723470275987905217356786358660968768399141240832 : Int) = (-5059644169314457878928448986263095552906432341939492952028626184379243395323274139985232038320230318806545573387388535997400668118053830023693186314025117587393 : Int) * 105164667865366674211141651798626574256990324450012164038178384773931089907447989984305234652598471459147503043273617351379939526086783931793304843841995706204160 * 864423843285 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogUp - q11EdgeS002G032082P03LogDown) / q11EdgeS002G032082P03LogDown)) = N3.frac (-5059644169314457878928448986263095552906432341939492952028626184379243395323274139985232038320230318806545573387388535997400668118053830023693186314025117587393) (21032933573073334842228330359725314851398064890002432807635676954786217981489597996861046930519694291829500608654723470275987905217356786358660968768399141240832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21032933573073334842228330359725314851398064890002432807635676954786217981489597996861046930519694291829500608654723470275987905217356786358660968768399141240832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5059644169314457878928448986263095552906432341939492952028626184379243395323274139985232038320230318806545573387388535997400668118053830023693186314025117587393 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 21032933573073334842228330359725314851398064890002432807635676954786217981489597996861046930519694291829500608654723470275987905217356786358660968768399141240832) * (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 : Int) = (11490913887427491700329662707573988383567224726625452187020009259849306492363768391182380542257365026189529389176224714962485281417280199002342441752027432206143181969054373451 : Int) * 21032933573073334842228330359725314851398064890002432807635676954786217981489597996861046930519694291829500608654723470275987905217356786358660968768399141240832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogUp - q11EdgeS002G032082P03LogDown) / q11EdgeS002G032082P03LogDown)) + ((q11EdgeS002G032082P03LogK : Rat) * L2.hi)) = N3.frac (11490913887427491700329662707573988383567224726625452187020009259849306492363768391182380542257365026189529389176224714962485281417280199002342441752027432206143181969054373451) (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1259750256169 : Int) * 10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 ≤ (11490913887373726099888870362610277519882909675266452368033639549426799573645070218746772504117948116456425074100321506243573790407639560325603153080485339517139370162596473269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5991196762995464482249057221811580353115756214300989342162478247634301214667840802946401106779948214976172231890011882666585447340117816306091503066737234531854114635061919744 rfl
  have hInt115 : (11490913887373726099888870362610277519882909675266452368033639549426799573645070218746772504117948116456425074100321506243573790407639560325603153080485339517139370162596473269 : Int) * 1099511627776 < ((1259750256169 : Int)+1) * 10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4038087510663924461531999353832586045599293953737585261698222814943050346635106239929388025586086431930442361928043971308704805925910009220461159195415981468145885364938080255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogK : Rat) * L2.lo))) = N3.frac (1259750256169) 1099511627776 := root129_rdn_cert (1259750256169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1259750256176 : Int)-1) * 10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 < (11490913887427491700329662707573988383567224726625452187020009259849306492363768391182380542257365026189529389176224714962485281417280199002342441752027432206143181969054373451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4931393980048745141812565146902668680176387127062252382590606779188143669161887104671843160728923516252398680933525873696012268005828818366378470081867993719147012560808574975 rfl
  have hInt119 : (11490913887427491700329662707573988383567224726625452187020009259849306492363768391182380542257365026189529389176224714962485281417280199002342441752027432206143181969054373451 : Int) * 1099511627776 ≤ (1259750256176 : Int) * 10029284273659388943781056575644166398715050168038574603860701062577351561302947042875789132366034646906614593818055853975290253266027825526552662262153216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5097890293610643801968491428741497718538663040976322221270094283389207892141059938203945971637111130654215912884529980279277985260199007160174192180285222280852987439191425024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogUp - q11EdgeS002G032082P03LogDown) / q11EdgeS002G032082P03LogDown)) + ((q11EdgeS002G032082P03LogK : Rat) * L2.hi))) = N3.frac (1259750256176) 1099511627776 := root129_rup_cert (1259750256176 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082P03LogPositive.lo = N3.frac (1259750256169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G032082P03LogPositive.hi = N3.frac (78734391011) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1259750256169 : Int) * 1099511627776 = (1259750256169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogK : Rat) * L2.lo))) = q11EdgeS002G032082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1259750256176 : Int) * 68719476736 = (78734391011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082P03LogY * q11EdgeS002G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P03LogY) * q11EdgeS002G032082P03LogP6) / ((1 : Rat) - (q11EdgeS002G032082P03LogY ^ 2))))) + ((q11EdgeS002G032082P03LogUp - q11EdgeS002G032082P03LogDown) / q11EdgeS002G032082P03LogDown)) + ((q11EdgeS002G032082P03LogK : Rat) * L2.hi))) = q11EdgeS002G032082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082P03LogValue : QI := ⟨((1259750256169 : Rat) / 1099511627776), ((78734391011 : Rat) / 68719476736)⟩
theorem q11EdgeS002G032082P03LogValue_exact : logI q11EdgeS002G032082P03LogArgument = q11EdgeS002G032082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P03LogArgument q11EdgeS002G032082P03LogK q11EdgeS002G032082P03LogPositive q11EdgeS002G032082P03LogValue q11EdgeS002G032082P03LogK_exact q11EdgeS002G032082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03LogArgument = N3.frac (4987488582341579020247243673280388330761441) (1585970161594404163093167147118577626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1585970161594404163093167147118577626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585970161594404163093167147118577626562499 rfl
  have hInt7 : (0 : Int) * 1585970161594404163093167147118577626562500 < (4987488582341579020247243673280388330761441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4987488582341579020247243673280388330761440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P03LogPositive.lo = N3.frac (1259750256169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G032082P03LogPositive.hi = N3.frac (78734391011) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G032082P03LogValue.lo = N3.frac (1259750256169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G032082P03LogValue.hi = N3.frac (78734391011) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1259750256169 : Int) * 1099511627776 = (1259750256169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G032082P03LogPositive.lo = q11EdgeS002G032082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78734391011 : Int) * 68719476736 = (78734391011 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G032082P03LogPositive.hi = q11EdgeS002G032082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P03AtanMagnitude : Rat := ((2219499498081286654479 : Rat) / 247609693587500000000)
def q11EdgeS002G032082P03AtanReduced : Rat := ((247609693587500000000 : Rat) / 2219499498081286654479)
def q11EdgeS002G032082P03AtanRatio : Rat := ((247609693587500000000 : Rat) / 2219499498081286654479)
def q11EdgeS002G032082P03AtanDown : Rat := ((122662671239 : Rat) / 1099511627776)
def q11EdgeS002G032082P03AtanUp : Rat := ((15332833905 : Rat) / 137438953472)
def q11EdgeS002G032082P03AtanIndex : Nat := 0
theorem q11EdgeS002G032082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P03AtanArgument = q11EdgeS002G032082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P03AtanArgument = N3.frac (2219499498081286654479) (247609693587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (247609693587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247609693587499999999 rfl
  have hInt5 : (0 : Int) * 247609693587500000000 ≤ (2219499498081286654479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219499498081286654479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P03AtanMagnitude = N3.frac (2219499498081286654479) (247609693587500000000) := rfl
  have hInt8 : (247609693587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (247609693587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2219499498081286654479 : Int) * 247609693587500000000 = (2219499498081286654479 : Int) * 247609693587500000000 := rfl
  have hBridge11 : q11EdgeS002G032082P03AtanArgument = q11EdgeS002G032082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P03AtanMagnitude = q11EdgeS002G032082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P03AtanMagnitude = N3.frac (2219499498081286654479) (247609693587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (247609693587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247609693587499999999 rfl
  have hInt5 : (1 : Int) * 247609693587500000000 < (2219499498081286654479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971889804493786654478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (247609693587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 247609693587500000000 * (2219499498081286654479 : Int) = (247609693587500000000 : Int) * 1 * (2219499498081286654479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P03AtanMagnitude) = N3.frac (247609693587500000000) (2219499498081286654479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P03AtanReduced = N3.frac (247609693587500000000) (2219499498081286654479) := rfl
  have hInt14 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (247609693587500000000 : Int) * 2219499498081286654479 = (247609693587500000000 : Int) * 2219499498081286654479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P03AtanMagnitude) = q11EdgeS002G032082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P03AtanIndex_exact : atIdx q11EdgeS002G032082P03AtanReduced = q11EdgeS002G032082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P03AtanReduced = N3.frac (247609693587500000000) (2219499498081286654479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2219499498081286654479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219499498081286654478 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (247609693587500000000 : Int) * 8 < (1 : Int) * 2219499498081286654479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238621949381286654478 rfl
  have hBridge13 : q11EdgeS002G032082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082P03AtanIndex]
theorem q11EdgeS002G032082P03AtanRatio_exact : (q11EdgeS002G032082P03AtanReduced - (q11EdgeS002G032082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P03AtanReduced * ((q11EdgeS002G032082P03AtanIndex : Rat) / 4)) = q11EdgeS002G032082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P03AtanReduced = N3.frac (247609693587500000000) (2219499498081286654479) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((247609693587500000000 : Int) * 1 - (0 : Int) * 2219499498081286654479) * (2219499498081286654479 : Int) = (247609693587500000000 : Int) * 2219499498081286654479 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082P03AtanReduced - ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (247609693587500000000) (2219499498081286654479) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247609693587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2219499498081286654479 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082P03AtanReduced * ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P03AtanReduced * ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (247609693587500000000 : Int) * 1 * (2219499498081286654479 : Int) = (247609693587500000000 : Int) * 2219499498081286654479 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P03AtanReduced - ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P03AtanReduced * ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (247609693587500000000) (2219499498081286654479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P03AtanRatio = N3.frac (247609693587500000000) (2219499498081286654479) := rfl
  have hInt35 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2219499498081286654479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (247609693587500000000 : Int) * 2219499498081286654479 = (247609693587500000000 : Int) * 2219499498081286654479 := rfl
  have hBridge38 : ((q11EdgeS002G032082P03AtanReduced - ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P03AtanReduced * ((q11EdgeS002G032082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P03AtanDown_exact : rdn q11EdgeS002G032082P03AtanRatio = q11EdgeS002G032082P03AtanDown := by
  have hBridge1 : q11EdgeS002G032082P03AtanRatio = N3.frac (247609693587500000000) (2219499498081286654479) := rfl
  have hInt2 : 0 < (2219499498081286654479 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (122662671239 : Int) * 2219499498081286654479 ≤ (247609693587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238337889924236170519 rfl
  have hInt4 : (247609693587500000000 : Int) * 1099511627776 < ((122662671239 : Int)+1) * 2219499498081286654479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981161608157050483959 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P03AtanRatio) = N3.frac (122662671239) 1099511627776 := root129_rdn_cert (122662671239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122662671239 : Int) * 1099511627776 = (122662671239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P03AtanRatio) = q11EdgeS002G032082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P03AtanUp_exact : rup q11EdgeS002G032082P03AtanRatio = q11EdgeS002G032082P03AtanUp := by
  have hBridge1 : q11EdgeS002G032082P03AtanRatio = N3.frac (247609693587500000000) (2219499498081286654479) := rfl
  have hInt2 : 0 < (2219499498081286654479 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((122662671240 : Int)-1) * 2219499498081286654479 < (247609693587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238337889924236170518 rfl
  have hInt4 : (247609693587500000000 : Int) * 1099511627776 ≤ (122662671240 : Int) * 2219499498081286654479 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981161608157050483960 rfl
  have hBridge5 : (rup q11EdgeS002G032082P03AtanRatio) = N3.frac (122662671240) 1099511627776 := root129_rup_cert (122662671240 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P03AtanUp = N3.frac (15332833905) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122662671240 : Int) * 137438953472 = (15332833905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P03AtanRatio) = q11EdgeS002G032082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P03AtanH0 : Rat := ((8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G032082P03AtanH1 : Rat := ((2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G032082P03AtanH2 : Rat := ((1213644288488115489651639698251175346188859793695510058838749627198126924693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G032082P03AtanH3 : Rat := ((143302320893781897258342455325469971510656634965215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G032082P03AtanH4 : Rat := ((13162768837521537941611847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P03AtanP1 : Rat := ((15046130915486997795121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082P03AtanP2 : Rat := ((226386055525973602386650995383882715491404641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082P03AtanP3 : Rat := ((3406234228884507514230996747270108596364663617148952725194226556561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082P03AtanP4 : Rat := ((51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082P03AtanP5 : Rat := ((771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082P03AtanP6 : Rat := ((11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082P03AtanH6_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 6 0 = q11EdgeS002G032082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P03AtanH5_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 5 1 = q11EdgeS002G032082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15046130915486997795121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH6)) = q11EdgeS002G032082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P03AtanDown ^ 2) 5 0 q11EdgeS002G032082P03AtanH6 q11EdgeS002G032082P03AtanH5 q11EdgeS002G032082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6052467f63ddd4c7 : q11EdgeS002G032082P03AtanH4 = N3.frac (13162768837521537941611847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanH4_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 4 2 = q11EdgeS002G032082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH4 = N3.frac (13162768837521537941611847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6052467f63ddd4c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15046130915486997795121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15046130915486997795121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH5) = N3.frac (-15046130915486997795121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15046130915486997795121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13162768837521537941611847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH5)) = N3.frac (13162768837521537941611847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13162768837521537941611847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13162768837521537941611847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH5)) = q11EdgeS002G032082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P03AtanDown ^ 2) 4 1 q11EdgeS002G032082P03AtanH5 q11EdgeS002G032082P03AtanH4 q11EdgeS002G032082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a3795830d0d8f842 : q11EdgeS002G032082P03AtanH3 = N3.frac (143302320893781897258342455325469971510656634965215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanH3_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 3 3 = q11EdgeS002G032082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH3 = N3.frac (143302320893781897258342455325469971510656634965215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3795830d0d8f842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P03AtanH4 = N3.frac (13162768837521537941611847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6052467f63ddd4c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15046130915486997795121 : Int) * (13162768837521537941611847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-198048743139641663403191873348863919325812398487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH4) = N3.frac (-198048743139641663403191873348863919325812398487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-198048743139641663403191873348863919325812398487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143302320893781897258342455325469971510656634965215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH4)) = N3.frac (143302320893781897258342455325469971510656634965215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143302320893781897258342455325469971510656634965215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143302320893781897258342455325469971510656634965215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH4)) = q11EdgeS002G032082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P03AtanDown ^ 2) 3 2 q11EdgeS002G032082P03AtanH4 q11EdgeS002G032082P03AtanH3 q11EdgeS002G032082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04e2b80f4ecc212e : q11EdgeS002G032082P03AtanH2 = N3.frac (1213644288488115489651639698251175346188859793695510058838749627198126924693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanH2_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 2 4 = q11EdgeS002G032082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH2 = N3.frac (1213644288488115489651639698251175346188859793695510058838749627198126924693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04e2b80f4ecc212e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P03AtanH3 = N3.frac (143302320893781897258342455325469971510656634965215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3795830d0d8f842
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15046130915486997795121 : Int) * (143302320893781897258342455325469971510656634965215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2156145480660970149917093952733437055917309367858775827904694059531716015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH3) = N3.frac (-2156145480660970149917093952733437055917309367858775827904694059531716015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2156145480660970149917093952733437055917309367858775827904694059531716015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213644288488115489651639698251175346188859793695510058838749627198126924693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH3)) = N3.frac (1213644288488115489651639698251175346188859793695510058838749627198126924693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213644288488115489651639698251175346188859793695510058838749627198126924693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213644288488115489651639698251175346188859793695510058838749627198126924693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH3)) = q11EdgeS002G032082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P03AtanDown ^ 2) 2 3 q11EdgeS002G032082P03AtanH3 q11EdgeS002G032082P03AtanH2 q11EdgeS002G032082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ba13b3d2127fbb8 : q11EdgeS002G032082P03AtanH1 = N3.frac (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanH1_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 1 5 = q11EdgeS002G032082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH1 = N3.frac (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ba13b3d2127fbb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P03AtanH2 = N3.frac (1213644288488115489651639698251175346188859793695510058838749627198126924693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04e2b80f4ecc212e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15046130915486997795121 : Int) * (1213644288488115489651639698251175346188859793695510058838749627198126924693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18260650849425255171492805730371036636808666923763264582969900100822410397839272729441595409822853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH2) = N3.frac (-18260650849425255171492805730371036636808666923763264582969900100822410397839272729441595409822853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18260650849425255171492805730371036636808666923763264582969900100822410397839272729441595409822853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH2)) = N3.frac (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH2)) = q11EdgeS002G032082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P03AtanDown ^ 2) 1 4 q11EdgeS002G032082P03AtanH2 q11EdgeS002G032082P03AtanH1 q11EdgeS002G032082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7d37216de480d5b : q11EdgeS002G032082P03AtanH0 = N3.frac (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanH0_exact : hsum (-q11EdgeS002G032082P03AtanDown ^ 2) 0 6 = q11EdgeS002G032082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge8 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (-15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P03AtanH0 = N3.frac (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7d37216de480d5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P03AtanH1 = N3.frac (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ba13b3d2127fbb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15046130915486997795121 : Int) * (2448804375639225889994757264895461655729315056398170684705863156933841372878800562547079615001922427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36845031222285191881737466524651155543719620502747060898269062214611341524025692843719749220570245037580112481125281078667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH1) = N3.frac (-36845031222285191881737466524651155543719620502747060898269062214611341524025692843719749220570245037580112481125281078667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36845031222285191881737466524651155543719620502747060898269062214611341524025692843719749220570245037580112481125281078667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH1)) = N3.frac (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P03AtanDown ^ 2)) * q11EdgeS002G032082P03AtanH1)) = q11EdgeS002G032082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P03AtanDown ^ 2) 0 5 q11EdgeS002G032082P03AtanH1 q11EdgeS002G032082P03AtanH0 q11EdgeS002G032082P03AtanH1_exact hBridge33
theorem q11EdgeS002G032082P03AtanP0_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec81d3dd98f74ab4 : q11EdgeS002G032082P03AtanP1 = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanP1_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP1 = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec81d3dd98f74ab4
  have hBridge2 : q11EdgeS002G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge10 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15046130915486997795121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03AtanP0 * (q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15046130915486997795121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15046130915486997795121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P03AtanP0 * (q11EdgeS002G032082P03AtanDown ^ 2)) = q11EdgeS002G032082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03AtanDown ^ 2) 0 q11EdgeS002G032082P03AtanP0 q11EdgeS002G032082P03AtanP1 q11EdgeS002G032082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ce3018c4cdce43f : q11EdgeS002G032082P03AtanP2 = N3.frac (226386055525973602386650995383882715491404641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanP2_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP2 = N3.frac (226386055525973602386650995383882715491404641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ce3018c4cdce43f
  have hBridge2 : q11EdgeS002G032082P03AtanP1 = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec81d3dd98f74ab4
  have hBridge3 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge10 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15046130915486997795121 : Int) * (15046130915486997795121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (226386055525973602386650995383882715491404641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03AtanP1 * (q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (226386055525973602386650995383882715491404641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226386055525973602386650995383882715491404641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (226386055525973602386650995383882715491404641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P03AtanP1 * (q11EdgeS002G032082P03AtanDown ^ 2)) = q11EdgeS002G032082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03AtanDown ^ 2) 1 q11EdgeS002G032082P03AtanP1 q11EdgeS002G032082P03AtanP2 q11EdgeS002G032082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b5e940063ba243b : q11EdgeS002G032082P03AtanP3 = N3.frac (3406234228884507514230996747270108596364663617148952725194226556561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanP3_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP3 = N3.frac (3406234228884507514230996747270108596364663617148952725194226556561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b5e940063ba243b
  have hBridge2 : q11EdgeS002G032082P03AtanP2 = N3.frac (226386055525973602386650995383882715491404641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ce3018c4cdce43f
  have hBridge3 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge10 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226386055525973602386650995383882715491404641 : Int) * (15046130915486997795121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3406234228884507514230996747270108596364663617148952725194226556561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03AtanP2 * (q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (3406234228884507514230996747270108596364663617148952725194226556561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3406234228884507514230996747270108596364663617148952725194226556561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3406234228884507514230996747270108596364663617148952725194226556561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P03AtanP2 * (q11EdgeS002G032082P03AtanDown ^ 2)) = q11EdgeS002G032082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03AtanDown ^ 2) 2 q11EdgeS002G032082P03AtanP2 q11EdgeS002G032082P03AtanP3 q11EdgeS002G032082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_42bed4ab47d4f922 : q11EdgeS002G032082P03AtanP4 = N3.frac (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanP4_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP4 = N3.frac (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42bed4ab47d4f922
  have hBridge2 : q11EdgeS002G032082P03AtanP3 = N3.frac (3406234228884507514230996747270108596364663617148952725194226556561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b5e940063ba243b
  have hBridge3 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge10 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3406234228884507514230996747270108596364663617148952725194226556561 : Int) * (15046130915486997795121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03AtanP3 * (q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P03AtanP3 * (q11EdgeS002G032082P03AtanDown ^ 2)) = q11EdgeS002G032082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03AtanDown ^ 2) 3 q11EdgeS002G032082P03AtanP3 q11EdgeS002G032082P03AtanP4 q11EdgeS002G032082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40ac954e277dfd44 : q11EdgeS002G032082P03AtanP5 = N3.frac (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanP5_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP5 = N3.frac (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40ac954e277dfd44
  have hBridge2 : q11EdgeS002G032082P03AtanP4 = N3.frac (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42bed4ab47d4f922
  have hBridge3 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge10 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51250646136609203033553237421151674752964287625820401096046740033590310742839151196338881 : Int) * (15046130915486997795121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03AtanP4 * (q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P03AtanP4 * (q11EdgeS002G032082P03AtanDown ^ 2)) = q11EdgeS002G032082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03AtanDown ^ 2) 4 q11EdgeS002G032082P03AtanP4 q11EdgeS002G032082P03AtanP5 q11EdgeS002G032082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4cba4385c61d294 : q11EdgeS002G032082P03AtanP6 = N3.frac (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanP6_exact : (q11EdgeS002G032082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P03AtanP6 = N3.frac (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4cba4385c61d294
  have hBridge2 : q11EdgeS002G032082P03AtanP5 = N3.frac (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40ac954e277dfd44
  have hBridge3 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122662671239 : Int) * (122662671239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15046130915486997795121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P03AtanDown ^ 2) = (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanDown) := pow_two q11EdgeS002G032082P03AtanDown
  have hBridge10 : (q11EdgeS002G032082P03AtanDown ^ 2) = N3.frac (15046130915486997795121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (771123931274719994703712426697302539610873249631018419601557738706885927058207130496785578502778299414524399601 : Int) * (15046130915486997795121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P03AtanP5 * (q11EdgeS002G032082P03AtanDown ^ 2)) = N3.frac (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P03AtanP5 * (q11EdgeS002G032082P03AtanDown ^ 2)) = q11EdgeS002G032082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P03AtanDown ^ 2) 5 q11EdgeS002G032082P03AtanP5 q11EdgeS002G032082P03AtanP6 q11EdgeS002G032082P03AtanP5_exact hBridge19
def q11EdgeS002G032082P03AtanSeries : QI := ⟨((17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Rat) / (45045 * 2 ^ 520)), ((17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P03AtanShifted : QI := ⟨((17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Rat) / (45045 * 2 ^ 520)), ((17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P03AtanPositive : QI := ⟨((4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G032082P03AtanValue : QI := ⟨((802475634723 : Rat) / 549755813888), ((200618908681 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0f491b164b62592e : q11EdgeS002G032082P03AtanSeries.lo = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f392a4921144bd1 : q11EdgeS002G032082P03AtanSeries.hi = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanSeries_exact : atser q11EdgeS002G032082P03AtanRatio = q11EdgeS002G032082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P03AtanRatio q11EdgeS002G032082P03AtanDown q11EdgeS002G032082P03AtanUp q11EdgeS002G032082P03AtanH0 q11EdgeS002G032082P03AtanP6 q11EdgeS002G032082P03AtanSeries
    q11EdgeS002G032082P03AtanDown_exact q11EdgeS002G032082P03AtanUp_exact q11EdgeS002G032082P03AtanH0_exact q11EdgeS002G032082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03AtanDown = N3.frac (122662671239) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P03AtanUp = N3.frac (15332833905) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G032082P03AtanH0 = N3.frac (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7d37216de480d5b
  have hBridge7 : q11EdgeS002G032082P03AtanP6 = N3.frac (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4cba4385c61d294
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (122662671239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122662671239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (122662671239 : Int) * (8910650796348853071276022464465784989008710951650512411059965608198732668764329046548001399895107340887824378404444783469173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1093004229158072905836646177782345143870836739969485628303737788913127828325087978207135823547845320839938704106193941851007709590215347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanH0) = N3.frac (1093004229158072905836646177782345143870836739969485628303737788913127828325087978207135823547845320839938704106193941851007709590215347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (122662671239 : Int) * (11602431622024435524575989980947315837822006744288547623989146071670865096576153394818535707216066878320765457045979112723543332146721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) = N3.frac (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) / (13 : Rat)) = N3.frac (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1093004229158072905836646177782345143870836739969485628303737788913127828325087978207135823547845320839938704106193941851007709590215347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanH0) - ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) / (13 : Rat))) = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1093004229158072905836646177782345143870836739969485628303737788913127828325087978207135823547845320839938704106193941851007709590215347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1423185255625360846375617163905898476394258655073906858154175214293711656756040688395859811517626771434097069644458512010868917646283818134857319 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17177693436508261657995571025275483051729699891722707795343152975143737751090978552949100036268960589618052694436364889635704661505364481675479930401910062090271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanH0) + ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) / (13 : Rat))) = N3.frac (17177693436508261657995571025275483051729699891722707795343152975143737751090978552949100036268960589618052694436364889635704661505364481675479930401910062090271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15332833905 : Int) * 1099511627776 - (122662671239 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082P03AtanUp - q11EdgeS002G032082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17177693436508261657995571025275483051729699891722707795343152975143737751090978552949100036268960589618052694436364889635704661505364481675479930401910062090271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanH0) + ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P03AtanUp - q11EdgeS002G032082P03AtanDown)) = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082P03AtanSeries.lo = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f491b164b62592e
  have hBridge52 : q11EdgeS002G032082P03AtanSeries.hi = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f392a4921144bd1
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanH0) - ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) / (13 : Rat))) = q11EdgeS002G032082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanH0) + ((q11EdgeS002G032082P03AtanDown * q11EdgeS002G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P03AtanUp - q11EdgeS002G032082P03AtanDown)) = q11EdgeS002G032082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9476ce0651ab845a : q11EdgeS002G032082P03AtanShifted.lo = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27204dc840354379 : q11EdgeS002G032082P03AtanShifted.hi = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanShifted_exact : atanS q11EdgeS002G032082P03AtanReduced = q11EdgeS002G032082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P03AtanReduced q11EdgeS002G032082P03AtanRatio q11EdgeS002G032082P03AtanIndex q11EdgeS002G032082P03AtanSeries q11EdgeS002G032082P03AtanShifted
    q11EdgeS002G032082P03AtanIndex_exact q11EdgeS002G032082P03AtanRatio_exact q11EdgeS002G032082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03AtanSeries.lo = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f491b164b62592e
  have hBridge5 : q11EdgeS002G032082P03AtanSeries.hi = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f392a4921144bd1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082P03AtanSeries.lo) = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082P03AtanSeries.hi) = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082P03AtanShifted.lo = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9476ce0651ab845a
  have hBridge17 : q11EdgeS002G032082P03AtanShifted.hi = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27204dc840354379
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082P03AtanSeries.lo) = q11EdgeS002G032082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082P03AtanSeries.hi) = q11EdgeS002G032082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c319760f2c9005c6 : q11EdgeS002G032082P03AtanPositive.lo = N3.frac (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8902c4eab792844 : q11EdgeS002G032082P03AtanPositive.hi = N3.frac (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P03AtanPositive_exact : atanP q11EdgeS002G032082P03AtanMagnitude = q11EdgeS002G032082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P03AtanMagnitude q11EdgeS002G032082P03AtanReduced q11EdgeS002G032082P03AtanShifted q11EdgeS002G032082P03AtanPositive
    q11EdgeS002G032082P03AtanReduced_exact q11EdgeS002G032082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03AtanMagnitude = N3.frac (2219499498081286654479) (247609693587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (247609693587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247609693587499999999 rfl
  have hInt7 : (1 : Int) * 247609693587500000000 < (2219499498081286654479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971889804493786654478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P03AtanShifted.lo = N3.frac (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9476ce0651ab845a
  have hBridge24 : q11EdgeS002G032082P03AtanShifted.hi = N3.frac (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27204dc840354379
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17177693436648880821444554895338067098945733067965153398679496600634188476337303422924236378627279778030547690277259293748068422833689935739953471213531903068191 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P03AtanShifted.hi) = N3.frac (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17177693436498398984174087274610100024783832015281295582863490800616729316855923131167780674298377281124235540910326596943068564017129160076191183542235500869601 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P03AtanShifted.lo) = N3.frac (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P03AtanPositive.lo = N3.frac (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c319760f2c9005c6
  have hBridge46 : q11EdgeS002G032082P03AtanPositive.hi = N3.frac (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8902c4eab792844
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P03AtanShifted.hi) = q11EdgeS002G032082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P03AtanShifted.lo) = q11EdgeS002G032082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P03AtanValue_exact : atanI q11EdgeS002G032082P03AtanArgument = q11EdgeS002G032082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P03AtanArgument q11EdgeS002G032082P03AtanMagnitude q11EdgeS002G032082P03AtanPositive q11EdgeS002G032082P03AtanValue
    q11EdgeS002G032082P03AtanMagnitude_exact q11EdgeS002G032082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03AtanArgument = N3.frac (2219499498081286654479) (247609693587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (247609693587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247609693587499999999 rfl
  have hInt7 : (0 : Int) * 247609693587500000000 ≤ (2219499498081286654479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219499498081286654479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P03AtanPositive.lo = N3.frac (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c319760f2c9005c6
  have hBridge10 : q11EdgeS002G032082P03AtanPositive.hi = N3.frac (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8902c4eab792844
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1604951269446 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1925889157058916831397727646979027375931736687672032740948311258914056370008079613967601840494730742795803334995051329705598269890518565240511702006023993280112748749737951232 rfl
  have hInt13 : (4304636094779454411830688488464123028274281241513246246813924709493569823729066348608646002264524288495910429090461516752146466740901002521439342057208052323032330168353030557 : Int) * 1099511627776 < ((1604951269446 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1023108441594717379297154950892956700300236131608164327897185934603750567172891692526736185681676312381430478735467538266605556531669585361231968499244845119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P03AtanPositive.lo) = N3.frac (1604951269446) 1099511627776 := root129_rdn_cert (1604951269446 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1604951269448 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2132724434571925488167683589330891030377545956556358162797745956685088630467472145628702795720682070754167003789978094461030979182427813340693214495840396985878453218101428223 rfl
  have hInt17 : (4304636094782324625111242871689171577176607832173730774582932584607149519237962495536555618469153634181410839111307325694509836485833824058256276405217438247370356077031718499 : Int) * 1099511627776 ≤ (1604951269448 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 816273164081708722527199008541093045854426862723838906047751236832718306713499160865635230455724984423066809940540773511172847239760337261050456009428441414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G032082P03AtanPositive.hi) = N3.frac (1604951269448) 1099511627776 := root129_rup_cert (1604951269448 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P03AtanValue.lo = N3.frac (802475634723) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G032082P03AtanValue.hi = N3.frac (200618908681) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1604951269446 : Int) * 549755813888 = (802475634723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P03AtanPositive.lo) = q11EdgeS002G032082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1604951269448 : Int) * 137438953472 = (200618908681 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P03AtanPositive.hi) = q11EdgeS002G032082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P03 : EV := ⟨⟨((-128033292907 : Rat) / 274877906944), ((-512133171621 : Rat) / 1099511627776)⟩, ⟨((1259750256169 : Rat) / 2199023255552), ((78734391011 : Rat) / 137438953472)⟩, ⟨((802475634723 : Rat) / 549755813888), ((200618908681 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G032082P03AtU_exact : edge q11EdgeS002G032082P03U q11EdgeS002G032082Y = q11EdgeS002G032082P03 := by
  refine q11Edge082_exact q11EdgeS002G032082P03U q11EdgeS002G032082Y q11EdgeS002G032082P03LogArgument q11EdgeS002G032082P03AtanArgument q11EdgeS002G032082P03LogValue q11EdgeS002G032082P03AtanValue q11EdgeS002G032082P03
    q11EdgeS002G032082P03LogArgument_exact q11EdgeS002G032082P03AtanArgument_exact q11EdgeS002G032082P03LogValue_exact q11EdgeS002G032082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P03U = N3.frac (2219499498081286654479) (1259353072650559011250) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (1259353072650559011250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259353072650559011249 rfl
  have hInt18 : (0 : Int) * 1259353072650559011250 ≤ (2219499498081286654479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219499498081286654479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P03LogValue.lo = N3.frac (1259750256169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G032082P03LogValue.hi = N3.frac (78734391011) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1259750256169 : Int) * (2199023255552 : Int) = (1259750256169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) = N3.frac (1259750256169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78734391011 : Int) * (137438953472 : Int) = (78734391011 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) = N3.frac (78734391011) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P03AtanValue.lo = N3.frac (802475634723) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G032082P03AtanValue.hi = N3.frac (200618908681) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1259750256169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-939272999383 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) - (1 : Rat)) = N3.frac (-939272999383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2219499498081286654479 : Int) * (-939272999383 : Int) * (2769346693709446650591665192960000 : Int) = (-2084715950691873169496299901186457 : Int) * 1259353072650559011250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2084715950691873169496299901186457) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (802475634723 : Int) * (4327104208921010391549476864 : Int) = (1241879662657478783992265625 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.lo) = N3.frac (1241879662657478783992265625) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2084715950691873169496299901186457 : Int) * 4327104208921010391549476864 + (1241879662657478783992265625 : Int) * 2769346693709446650591665192960000) * (2769346693709446650591665192960000 : Int) = (-1289912966591086747741249901186457 : Int) * 2769346693709446650591665192960000 * 4327104208921010391549476864 := rfl
  have hBridge57 : ((q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.lo)) = N3.frac (-1289912966591086747741249901186457) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78734391011 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-58704562461 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) - (1 : Rat)) = N3.frac (-58704562461) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1259353072650559011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173084168356840415661979074560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2219499498081286654479 : Int) * (-58704562461 : Int) * (173084168356840415661979074560000 : Int) = (-130294746917271042063108180912819 : Int) * 1259353072650559011250 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) - (1 : Rat))) = N3.frac (-130294746917271042063108180912819) (173084168356840415661979074560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081776052230252597887369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (200618908681 : Int) * (1081776052230252597887369216 : Int) = (310469915664756586144296875 : Int) * 1007482458120447209 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.hi) = N3.frac (310469915664756586144296875) (1081776052230252597887369216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173084168356840415661979074560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081776052230252597887369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173084168356840415661979074560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130294746917271042063108180912819 : Int) * 1081776052230252597887369216 + (310469915664756586144296875 : Int) * 173084168356840415661979074560000) * (173084168356840415661979074560000 : Int) = (-80619560410909988280020680912819 : Int) * 173084168356840415661979074560000 * 1081776052230252597887369216 := rfl
  have hBridge77 : ((q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.hi)) = N3.frac (-80619560410909988280020680912819) (173084168356840415661979074560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2769346693709446650591665192960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-512133171628 : Int) * 2769346693709446650591665192960000 ≤ (-1289912966591086747741249901186457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 999493690567447898176927582650368 rfl
  have hInt80 : (-1289912966591086747741249901186457 : Int) * 1099511627776 < ((-512133171628 : Int)+1) * 2769346693709446650591665192960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1769853003141998752414737610309631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.lo))) = N3.frac (-512133171628) 1099511627776 := root129_rdn_cert (-512133171628 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173084168356840415661979074560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-512133171621 : Int)-1) * 173084168356840415661979074560000 < (-80619560410909988280020680912819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159685688699524762411701901459455 rfl
  have hInt84 : (-80619560410909988280020680912819 : Int) * 1099511627776 ≤ (-512133171621 : Int) * 173084168356840415661979074560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13398479657315653250277173100544 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.hi))) = N3.frac (-512133171621) 1099511627776 := root129_rup_cert (-512133171621 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P03.g.lo = N3.frac (-128033292907) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-512133171628 : Int) * 274877906944 = (-128033292907 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.lo))) = q11EdgeS002G032082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P03.g.hi = N3.frac (-512133171621) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-512133171621 : Int) * 1099511627776 = (-512133171621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P03AtanValue.hi))) = q11EdgeS002G032082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P03.l.lo = N3.frac (1259750256169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1259750256169 : Int) * 2199023255552 = (1259750256169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.lo) = q11EdgeS002G032082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P03.l.hi = N3.frac (78734391011) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78734391011 : Int) * 137438953472 = (78734391011 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P03LogValue.hi) = q11EdgeS002G032082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P03.a.lo = N3.frac (802475634723) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (802475634723 : Int) * 549755813888 = (802475634723 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G032082P03AtanValue.lo = q11EdgeS002G032082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P03.a.hi = N3.frac (200618908681) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (200618908681 : Int) * 137438953472 = (200618908681 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G032082P03AtanValue.hi = q11EdgeS002G032082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P03_exact : edge (q11EdgeS002G032082X - pinnedEdge 3) q11EdgeS002G032082Y = q11EdgeS002G032082P03 := by
  rw [q11EdgeS002G032082P03U_exact]
  exact q11EdgeS002G032082P03AtU_exact

end Li2Lean.P0.Q11Data
end
