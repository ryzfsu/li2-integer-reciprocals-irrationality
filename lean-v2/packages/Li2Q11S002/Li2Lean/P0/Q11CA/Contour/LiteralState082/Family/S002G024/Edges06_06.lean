/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P06U : Rat := ((69948961855891704201 : Rat) / 50322585762570245000)
def q11EdgeS002G024082P06LogArgument : Rat := ((4977440864591723697534179642092081048401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082P06AtanArgument : Rat := ((23316320618630568067 : Rat) / 3065644755000000000)
theorem q11EdgeS002G024082P06U_exact : q11EdgeS002G024082X - pinnedEdge 6 = q11EdgeS002G024082P06U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (32 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (69948961855891704201 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 6) = N3.frac (69948961855891704201) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P06U = N3.frac (69948961855891704201) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (69948961855891704201 : Int) * 50322585762570245000 = (69948961855891704201 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 6) = q11EdgeS002G024082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P06LogArgument_exact : q11EdgeS002G024082P06U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P06LogArgument := by
  have hBridge1 : q11EdgeS002G024082P06U = N3.frac (69948961855891704201) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69948961855891704201 : Int) * (69948961855891704201 : Int) * (2532362637831237526480028559360025000000 : Int) = (4892857264716992607309179642092081048401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082P06U * q11EdgeS002G024082P06U) = N3.frac (4892857264716992607309179642092081048401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06U ^ 2) = (q11EdgeS002G024082P06U * q11EdgeS002G024082P06U) := pow_two q11EdgeS002G024082P06U
  have hBridge8 : (q11EdgeS002G024082P06U ^ 2) = N3.frac (4892857264716992607309179642092081048401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4892857264716992607309179642092081048401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (4977440864591723697534179642092081048401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P06U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (4977440864591723697534179642092081048401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P06LogArgument = N3.frac (4977440864591723697534179642092081048401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4977440864591723697534179642092081048401 : Int) * 2532362637831237526480028559360025000000 = (4977440864591723697534179642092081048401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P06U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P06AtanArgument_exact : q11EdgeS002G024082P06U / q11EdgeS002G024082Y = q11EdgeS002G024082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P06U = N3.frac (69948961855891704201) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69948961855891704201 : Int) * 10064517152514049 * (3065644755000000000 : Int) = (23316320618630568067 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P06U / q11EdgeS002G024082Y) = N3.frac (23316320618630568067) (3065644755000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P06AtanArgument = N3.frac (23316320618630568067) (3065644755000000000) := rfl
  have hInt10 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23316320618630568067 : Int) * 3065644755000000000 = (23316320618630568067 : Int) * 3065644755000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P06U / q11EdgeS002G024082Y) = q11EdgeS002G024082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P06LogK : Int := 1
def q11EdgeS002G024082P06LogDown : Rat := ((67535179715 : Rat) / 68719476736)
def q11EdgeS002G024082P06LogUp : Rat := ((1080562875441 : Rat) / 1099511627776)
def q11EdgeS002G024082P06LogY : Rat := ((-1184297021 : Rat) / 136254656451)
theorem q11EdgeS002G024082P06LogK_exact : logRed q11EdgeS002G024082P06LogArgument = q11EdgeS002G024082P06LogK := by
  have hBridge1 : q11EdgeS002G024082P06LogArgument = N3.frac (4977440864591723697534179642092081048401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-678079249325049145155418085875692488399 : Int) * 4977440864591723697534179642092081048401 + (1332786748075179895627756837803831647218 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P06LogArgument.num = (4977440864591723697534179642092081048401 : Int) ∧ q11EdgeS002G024082P06LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (-678079249325049145155418085875692488399) (1332786748075179895627756837803831647218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 4977440864591723697534179642092081048401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4977440864591723697534179642092081048401 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4977440864591723697534179642092081048401 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5064725275662475052960057118720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4977440864591723697534179642092081048401 : Int) * 1 * (5064725275662475052960057118720050000000 : Int) = (4977440864591723697534179642092081048401 : Int) * 2532362637831237526480028559360025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P06LogArgument / pow2z (1 : Int)) = N3.frac (4977440864591723697534179642092081048401) (5064725275662475052960057118720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5064725275662475052960057118720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5064725275662475052960057118720049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4977440864591723697534179642092081048401 : Int) * 3 ≤ (4 : Int) * 5064725275662475052960057118720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5326578508874729119237689548603956854797 rfl
  have hBridge42 : (q11EdgeS002G024082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5064725275662475052960057118720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5064725275662475052960057118720049999999 rfl
  have hInt45 : (2 : Int) * 5064725275662475052960057118720050000000 ≤ (4977440864591723697534179642092081048401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4802872042450220986682424688836143145203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4977440864591723697534179642092081048401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G024082P06LogDown_exact : rdn (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK) = q11EdgeS002G024082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogArgument = N3.frac (4977440864591723697534179642092081048401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5064725275662475052960057118720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4977440864591723697534179642092081048401 : Int) * 1 * (5064725275662475052960057118720050000000 : Int) = (4977440864591723697534179642092081048401 : Int) * 2532362637831237526480028559360025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK) = N3.frac (4977440864591723697534179642092081048401) (5064725275662475052960057118720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5064725275662475052960057118720050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080562875440 : Int) * 5064725275662475052960057118720050000000 ≤ (4977440864591723697534179642092081048401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2536230199653732002686439226132151986176 rfl
  have hInt18 : (4977440864591723697534179642092081048401 : Int) * 1099511627776 < ((1080562875440 : Int)+1) * 5064725275662475052960057118720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2528495076008743050273617892587898013823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK)) = N3.frac (1080562875440) 1099511627776 := root129_rdn_cert (1080562875440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P06LogDown = N3.frac (67535179715) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080562875440 : Int) * 68719476736 = (67535179715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK)) = q11EdgeS002G024082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P06LogUp_exact : rup (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK) = q11EdgeS002G024082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogArgument = N3.frac (4977440864591723697534179642092081048401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5064725275662475052960057118720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4977440864591723697534179642092081048401 : Int) * 1 * (5064725275662475052960057118720050000000 : Int) = (4977440864591723697534179642092081048401 : Int) * 2532362637831237526480028559360025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK) = N3.frac (4977440864591723697534179642092081048401) (5064725275662475052960057118720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5064725275662475052960057118720050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080562875441 : Int)-1) * 5064725275662475052960057118720050000000 < (4977440864591723697534179642092081048401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2536230199653732002686439226132151986175 rfl
  have hInt18 : (4977440864591723697534179642092081048401 : Int) * 1099511627776 ≤ (1080562875441 : Int) * 5064725275662475052960057118720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2528495076008743050273617892587898013824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK)) = N3.frac (1080562875441) 1099511627776 := root129_rup_cert (1080562875441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P06LogUp = N3.frac (1080562875441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080562875441 : Int) * 1099511627776 = (1080562875441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P06LogArgument / pow2z q11EdgeS002G024082P06LogK)) = q11EdgeS002G024082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P06LogY_exact : logCoordinate q11EdgeS002G024082P06LogDown = q11EdgeS002G024082P06LogY := by
  have hBridge1 : q11EdgeS002G024082P06LogDown = N3.frac (67535179715) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((67535179715 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-1184297021 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P06LogDown - (1 : Rat)) = N3.frac (-1184297021) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((67535179715 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136254656451 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P06LogDown + (1 : Rat)) = N3.frac (136254656451) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1184297021 : Int) * 68719476736 * (136254656451 : Int) = (-1184297021 : Int) * 68719476736 * (136254656451 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P06LogDown - (1 : Rat)) / (q11EdgeS002G024082P06LogDown + (1 : Rat))) = N3.frac (-1184297021) (136254656451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P06LogDown = ((q11EdgeS002G024082P06LogDown - (1 : Rat)) / (q11EdgeS002G024082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P06LogDown = N3.frac (-1184297021) (136254656451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt23 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1184297021 : Int) * 136254656451 = (-1184297021 : Int) * 136254656451 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P06LogDown = q11EdgeS002G024082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P06LogH0 : Rat := ((283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924 : Rat) / 283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795)
def q11EdgeS002G024082P06LogH1 : Rat := ((5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769 : Rat) / 15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795)
def q11EdgeS002G024082P06LogH2 : Rat := ((164248353631342695307448525522955371323490803880686573503728549050144 : Rat) / 821197451841319398849566548411548014665850870884827536219937880695795)
def q11EdgeS002G024082P06LogH3 : Rat := ((1263869874498997693780076796782379538966688717 : Rat) / 8846569274155067049662261727075185618077430559)
def q11EdgeS002G024082P06LogH4 : Rat := ((7564121055010590382940 : Rat) / 68072881816793465023137)
def q11EdgeS002G024082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P06LogP1 : Rat := ((1402559433949474441 : Rat) / 18565331404580035915401)
def q11EdgeS002G024082P06LogP2 : Rat := ((1967172965760670157135405620112262481 : Rat) / 344671530161885729207620586769163076028990801)
def q11EdgeS002G024082P06LogP3 : Rat := ((2759077001337994401307779848001189674162882049392748121 : Rat) / 6398941183179112198827791286323750763630006786115539243272243226201)
def q11EdgeS002G024082P06LogP4 : Rat := ((3869769477219630762376762648344208712851341130052945375697689304640275361 : Rat) / 118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601)
def q11EdgeS002G024082P06LogP5 : Rat := ((5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201 : Rat) / 2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001)
def q11EdgeS002G024082P06LogP6 : Rat := ((7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641 : Rat) / 40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401)
theorem q11EdgeS002G024082P06LogH6_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 6 0 = q11EdgeS002G024082P06LogH6 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P06LogH5_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 5 1 = q11EdgeS002G024082P06LogH5 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1402559433949474441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18565331404580035915401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH6)) = q11EdgeS002G024082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 5 0 q11EdgeS002G024082P06LogH6 q11EdgeS002G024082P06LogH5 q11EdgeS002G024082P06LogH6_exact hBridge32
theorem q11EdgeS002G024082P06LogH4_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 4 2 = q11EdgeS002G024082P06LogH4 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH4 = N3.frac (7564121055010590382940) (68072881816793465023137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204218645450380395069411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1402559433949474441 : Int) * (1 : Int) * (204218645450380395069411 : Int) = (1402559433949474441 : Int) * 18565331404580035915401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH5) = N3.frac (1402559433949474441) (204218645450380395069411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204218645450380395069411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68072881816793465023137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204218645450380395069411 + (1402559433949474441 : Int) * 9) * (68072881816793465023137 : Int) = (7564121055010590382940 : Int) * 9 * 204218645450380395069411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH5)) = N3.frac (7564121055010590382940) (68072881816793465023137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68072881816793465023137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68072881816793465023137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7564121055010590382940 : Int) * 68072881816793465023137 = (7564121055010590382940 : Int) * 68072881816793465023137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH5)) = q11EdgeS002G024082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 4 1 q11EdgeS002G024082P06LogH5 q11EdgeS002G024082P06LogH4 q11EdgeS002G024082P06LogH5_exact hBridge32
theorem q11EdgeS002G024082P06LogH3_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 3 3 = q11EdgeS002G024082P06LogH3 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH3 = N3.frac (1263869874498997693780076796782379538966688717) (8846569274155067049662261727075185618077430559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P06LogH4 = N3.frac (7564121055010590382940) (68072881816793465023137) := rfl
  have hInt19 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68072881816793465023137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1263795610593581007094608818153597945439632937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1402559433949474441 : Int) * (7564121055010590382940 : Int) * (1263795610593581007094608818153597945439632937 : Int) = (10609129345240955066854089825941932436540 : Int) * 18565331404580035915401 * 68072881816793465023137 := rfl
  have hBridge23 : ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH4) = N3.frac (10609129345240955066854089825941932436540) (1263795610593581007094608818153597945439632937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1263795610593581007094608818153597945439632937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8846569274155067049662261727075185618077430559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1263795610593581007094608818153597945439632937 + (10609129345240955066854089825941932436540 : Int) * 7) * (8846569274155067049662261727075185618077430559 : Int) = (1263869874498997693780076796782379538966688717 : Int) * 7 * 1263795610593581007094608818153597945439632937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH4)) = N3.frac (1263869874498997693780076796782379538966688717) (8846569274155067049662261727075185618077430559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8846569274155067049662261727075185618077430559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8846569274155067049662261727075185618077430559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1263869874498997693780076796782379538966688717 : Int) * 8846569274155067049662261727075185618077430559 = (1263869874498997693780076796782379538966688717 : Int) * 8846569274155067049662261727075185618077430559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH4)) = q11EdgeS002G024082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 3 2 q11EdgeS002G024082P06LogH4 q11EdgeS002G024082P06LogH3 q11EdgeS002G024082P06LogH4_exact hBridge32
theorem q11EdgeS002G024082P06LogH2_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 2 4 = q11EdgeS002G024082P06LogH2 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH2 = N3.frac (164248353631342695307448525522955371323490803880686573503728549050144) (821197451841319398849566548411548014665850870884827536219937880695795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P06LogH3 = N3.frac (1263869874498997693780076796782379538966688717) (8846569274155067049662261727075185618077430559) := rfl
  have hInt19 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8846569274155067049662261727075185618077430559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164239490368263879769913309682309602933170174176965507243987576139159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1402559433949474441 : Int) * (1263869874498997693780076796782379538966688717 : Int) * (164239490368263879769913309682309602933170174176965507243987576139159 : Int) = (1772652615763107507043168129153678064125940744213251948194582197 : Int) * 18565331404580035915401 * 8846569274155067049662261727075185618077430559 := rfl
  have hBridge23 : ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH3) = N3.frac (1772652615763107507043168129153678064125940744213251948194582197) (164239490368263879769913309682309602933170174176965507243987576139159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164239490368263879769913309682309602933170174176965507243987576139159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (821197451841319398849566548411548014665850870884827536219937880695795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164239490368263879769913309682309602933170174176965507243987576139159 + (1772652615763107507043168129153678064125940744213251948194582197 : Int) * 5) * (821197451841319398849566548411548014665850870884827536219937880695795 : Int) = (164248353631342695307448525522955371323490803880686573503728549050144 : Int) * 5 * 164239490368263879769913309682309602933170174176965507243987576139159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH3)) = N3.frac (164248353631342695307448525522955371323490803880686573503728549050144) (821197451841319398849566548411548014665850870884827536219937880695795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (821197451841319398849566548411548014665850870884827536219937880695795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (821197451841319398849566548411548014665850870884827536219937880695795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164248353631342695307448525522955371323490803880686573503728549050144 : Int) * 821197451841319398849566548411548014665850870884827536219937880695795 = (164248353631342695307448525522955371323490803880686573503728549050144 : Int) * 821197451841319398849566548411548014665850870884827536219937880695795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH3)) = q11EdgeS002G024082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 2 3 q11EdgeS002G024082P06LogH3 q11EdgeS002G024082P06LogH2 q11EdgeS002G024082P06LogH3_exact hBridge32
theorem q11EdgeS002G024082P06LogH1_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 1 5 = q11EdgeS002G024082P06LogH1 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH1 = N3.frac (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769) (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P06LogH2 = N3.frac (164248353631342695307448525522955371323490803880686573503728549050144) (821197451841319398849566548411548014665850870884827536219937880695795) := rfl
  have hInt19 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (821197451841319398849566548411548014665850870884827536219937880695795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1402559433949474441 : Int) * (164248353631342695307448525522955371323490803880686573503728549050144 : Int) * (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) = (230368077896309115508396190340635325994962005326928821367357852215340732733478555369504 : Int) * 18565331404580035915401 * 821197451841319398849566548411548014665850870884827536219937880695795 := rfl
  have hBridge23 : ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH2) = N3.frac (230368077896309115508396190340635325994962005326928821367357852215340732733478555369504) (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 + (230368077896309115508396190340635325994962005326928821367357852215340732733478555369504 : Int) * 3) * (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) = (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769 : Int) * 3 * 15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH2)) = N3.frac (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769) (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769 : Int) * 15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 = (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769 : Int) * 15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH2)) = q11EdgeS002G024082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 1 4 q11EdgeS002G024082P06LogH2 q11EdgeS002G024082P06LogH1 q11EdgeS002G024082P06LogH2_exact hBridge32
theorem q11EdgeS002G024082P06LogH0_exact : hsum (q11EdgeS002G024082P06LogY ^ 2) 0 6 = q11EdgeS002G024082P06LogH0 := by
  have hBridge1 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt2 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge6 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge8 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P06LogH0 = N3.frac (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924) (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P06LogH1 = N3.frac (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769) (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795) := rfl
  have hInt19 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1402559433949474441 : Int) * (5082164648754812534435510937363715979369239620266996564933432086593612486113707271767515769 : Int) * (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) = (7128037972995579463265600172567101996599960662637190331774041024355834662575295454041656299086296093729960129 : Int) * 18565331404580035915401 * 15245802842030748675960007623520126032129733974785008908336194186224191436142921379636438795 := rfl
  have hBridge23 : ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH1) = N3.frac (7128037972995579463265600172567101996599960662637190331774041024355834662575295454041656299086296093729960129) (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 + (7128037972995579463265600172567101996599960662637190331774041024355834662575295454041656299086296093729960129 : Int) * 1) * (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) = (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924 : Int) * 1 * 283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH1)) = N3.frac (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924) (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924 : Int) * 283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 = (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924 : Int) * 283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P06LogY ^ 2) * q11EdgeS002G024082P06LogH1)) = q11EdgeS002G024082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 0 5 q11EdgeS002G024082P06LogH1 q11EdgeS002G024082P06LogH0 q11EdgeS002G024082P06LogH1_exact hBridge32
theorem q11EdgeS002G024082P06LogP0_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P06LogP0 := by
  have hBridge1 : q11EdgeS002G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P06LogP1_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P06LogP1 := by
  have hBridge1 : q11EdgeS002G024082P06LogP1 = N3.frac (1402559433949474441) (18565331404580035915401) := rfl
  have hBridge2 : q11EdgeS002G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt4 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge8 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge10 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1402559433949474441 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 1 * 18565331404580035915401 := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogP0 * (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1402559433949474441 : Int) * 18565331404580035915401 = (1402559433949474441 : Int) * 18565331404580035915401 := rfl
  have hBridge19 : (q11EdgeS002G024082P06LogP0 * (q11EdgeS002G024082P06LogY ^ 2)) = q11EdgeS002G024082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 0 q11EdgeS002G024082P06LogP0 q11EdgeS002G024082P06LogP1 q11EdgeS002G024082P06LogP0_exact hBridge19
theorem q11EdgeS002G024082P06LogP2_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P06LogP2 := by
  have hBridge1 : q11EdgeS002G024082P06LogP2 = N3.frac (1967172965760670157135405620112262481) (344671530161885729207620586769163076028990801) := rfl
  have hBridge2 : q11EdgeS002G024082P06LogP1 = N3.frac (1402559433949474441) (18565331404580035915401) := rfl
  have hBridge3 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt4 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge8 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge10 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge9.trans hBridge8
  have hInt11 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (344671530161885729207620586769163076028990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1402559433949474441 : Int) * (1402559433949474441 : Int) * (344671530161885729207620586769163076028990801 : Int) = (1967172965760670157135405620112262481 : Int) * 18565331404580035915401 * 18565331404580035915401 := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogP1 * (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (1967172965760670157135405620112262481) (344671530161885729207620586769163076028990801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (344671530161885729207620586769163076028990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (344671530161885729207620586769163076028990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1967172965760670157135405620112262481 : Int) * 344671530161885729207620586769163076028990801 = (1967172965760670157135405620112262481 : Int) * 344671530161885729207620586769163076028990801 := rfl
  have hBridge19 : (q11EdgeS002G024082P06LogP1 * (q11EdgeS002G024082P06LogY ^ 2)) = q11EdgeS002G024082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 1 q11EdgeS002G024082P06LogP1 q11EdgeS002G024082P06LogP2 q11EdgeS002G024082P06LogP1_exact hBridge19
theorem q11EdgeS002G024082P06LogP3_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P06LogP3 := by
  have hBridge1 : q11EdgeS002G024082P06LogP3 = N3.frac (2759077001337994401307779848001189674162882049392748121) (6398941183179112198827791286323750763630006786115539243272243226201) := rfl
  have hBridge2 : q11EdgeS002G024082P06LogP2 = N3.frac (1967172965760670157135405620112262481) (344671530161885729207620586769163076028990801) := rfl
  have hBridge3 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt4 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge8 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge10 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge9.trans hBridge8
  have hInt11 : (344671530161885729207620586769163076028990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6398941183179112198827791286323750763630006786115539243272243226201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1967172965760670157135405620112262481 : Int) * (1402559433949474441 : Int) * (6398941183179112198827791286323750763630006786115539243272243226201 : Int) = (2759077001337994401307779848001189674162882049392748121 : Int) * 344671530161885729207620586769163076028990801 * 18565331404580035915401 := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogP2 * (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (2759077001337994401307779848001189674162882049392748121) (6398941183179112198827791286323750763630006786115539243272243226201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6398941183179112198827791286323750763630006786115539243272243226201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6398941183179112198827791286323750763630006786115539243272243226201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2759077001337994401307779848001189674162882049392748121 : Int) * 6398941183179112198827791286323750763630006786115539243272243226201 = (2759077001337994401307779848001189674162882049392748121 : Int) * 6398941183179112198827791286323750763630006786115539243272243226201 := rfl
  have hBridge19 : (q11EdgeS002G024082P06LogP2 * (q11EdgeS002G024082P06LogY ^ 2)) = q11EdgeS002G024082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 2 q11EdgeS002G024082P06LogP2 q11EdgeS002G024082P06LogP3 q11EdgeS002G024082P06LogP2_exact hBridge19
theorem q11EdgeS002G024082P06LogP4_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P06LogP4 := by
  have hBridge1 : q11EdgeS002G024082P06LogP4 = N3.frac (3869769477219630762376762648344208712851341130052945375697689304640275361) (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601) := rfl
  have hBridge2 : q11EdgeS002G024082P06LogP3 = N3.frac (2759077001337994401307779848001189674162882049392748121) (6398941183179112198827791286323750763630006786115539243272243226201) := rfl
  have hBridge3 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt4 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge8 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge10 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge9.trans hBridge8
  have hInt11 : (6398941183179112198827791286323750763630006786115539243272243226201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2759077001337994401307779848001189674162882049392748121 : Int) * (1402559433949474441 : Int) * (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 : Int) = (3869769477219630762376762648344208712851341130052945375697689304640275361 : Int) * 6398941183179112198827791286323750763630006786115539243272243226201 * 18565331404580035915401 := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogP3 * (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (3869769477219630762376762648344208712851341130052945375697689304640275361) (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3869769477219630762376762648344208712851341130052945375697689304640275361 : Int) * 118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 = (3869769477219630762376762648344208712851341130052945375697689304640275361 : Int) * 118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 := rfl
  have hBridge19 : (q11EdgeS002G024082P06LogP3 * (q11EdgeS002G024082P06LogY ^ 2)) = q11EdgeS002G024082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 3 q11EdgeS002G024082P06LogP3 q11EdgeS002G024082P06LogP4 q11EdgeS002G024082P06LogP3_exact hBridge19
theorem q11EdgeS002G024082P06LogP5_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P06LogP5 := by
  have hBridge1 : q11EdgeS002G024082P06LogP5 = N3.frac (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201) (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001) := rfl
  have hBridge2 : q11EdgeS002G024082P06LogP4 = N3.frac (3869769477219630762376762648344208712851341130052945375697689304640275361) (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601) := rfl
  have hBridge3 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt4 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge8 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge10 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge9.trans hBridge8
  have hInt11 : (118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3869769477219630762376762648344208712851341130052945375697689304640275361 : Int) * (1402559433949474441 : Int) * (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 : Int) = (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201 : Int) * 118798463704135703968519539923533449601010914089233835649372941710837855346568218542621601 * 18565331404580035915401 := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogP4 * (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201) (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201 : Int) * 2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 = (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201 : Int) * 2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 := rfl
  have hBridge19 : (q11EdgeS002G024082P06LogP4 * (q11EdgeS002G024082P06LogY ^ 2)) = q11EdgeS002G024082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 4 q11EdgeS002G024082P06LogP4 q11EdgeS002G024082P06LogP5 q11EdgeS002G024082P06LogP4_exact hBridge19
theorem q11EdgeS002G024082P06LogP6_exact : (q11EdgeS002G024082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P06LogP6 := by
  have hBridge1 : q11EdgeS002G024082P06LogP6 = N3.frac (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641) (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401) := rfl
  have hBridge2 : q11EdgeS002G024082P06LogP5 = N3.frac (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201) (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001) := rfl
  have hBridge3 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hInt4 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge8 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge10 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge9.trans hBridge8
  have hInt11 : (2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5427581687484118949730481104771312308056733971878494961675851701520527416803034467471548201 : Int) * (1402559433949474441 : Int) * (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 : Int) = (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641 : Int) * 2205532849022252125207264068210915090348401283469364651049418723711705944534538301806298240280321146470391177001 * 18565331404580035915401 := rfl
  have hBridge15 : (q11EdgeS002G024082P06LogP5 * (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641) (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641 : Int) * 40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 = (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641 : Int) * 40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 := rfl
  have hBridge19 : (q11EdgeS002G024082P06LogP5 * (q11EdgeS002G024082P06LogY ^ 2)) = q11EdgeS002G024082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06LogY ^ 2) 5 q11EdgeS002G024082P06LogP5 q11EdgeS002G024082P06LogP6 q11EdgeS002G024082P06LogP5_exact hBridge19
def q11EdgeS002G024082P06LogPositive : QI := ⟨((371504726253 : Rat) / 549755813888), ((185752363127 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082P06LogPositive_exact : logPos q11EdgeS002G024082P06LogArgument q11EdgeS002G024082P06LogK = q11EdgeS002G024082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P06LogArgument q11EdgeS002G024082P06LogK q11EdgeS002G024082P06LogDown q11EdgeS002G024082P06LogUp q11EdgeS002G024082P06LogY q11EdgeS002G024082P06LogH0 q11EdgeS002G024082P06LogP6 q11EdgeS002G024082P06LogPositive
    q11EdgeS002G024082P06LogDown_exact q11EdgeS002G024082P06LogUp_exact q11EdgeS002G024082P06LogY_exact q11EdgeS002G024082P06LogH0_exact q11EdgeS002G024082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P06LogDown = N3.frac (67535179715) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G024082P06LogUp = N3.frac (1080562875441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P06LogY = N3.frac (-1184297021) (136254656451) := rfl
  have hBridge7 : q11EdgeS002G024082P06LogH0 = N3.frac (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924) (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795) := rfl
  have hBridge8 : q11EdgeS002G024082P06LogP6 = N3.frac (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641) (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (67535179715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67535179714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136254656451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136254656450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1184297021 : Int) * 1 < (0 : Int) * 136254656451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184297020 rfl
  have hBridge16 : q11EdgeS002G024082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082P06LogY) = N3.frac (1184297021) (136254656451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1184297021) (136254656451))
  have hInt18 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1184297021 : Int) * (283050510329162018314395487687240003696708098005897767408340510250693285383261657360595649158940300093127264341924 : Int) * (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) = (-335215876175356307716086017483840516090040387974960766372248556843516021064099624075676150084494152917136641734020118608404 : Int) * 136254656451 * 283043382291189022734932222087067436594711498045235130218008736209668929548599082065141607502641213797033534381795 := rfl
  have hBridge22 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0) = N3.frac (-335215876175356307716086017483840516090040387974960766372248556843516021064099624075676150084494152917136641734020118608404) (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-335215876175356307716086017483840516090040387974960766372248556843516021064099624075676150084494152917136641734020118608404 : Int) * (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) = (-670431752350712615432172034967681032180080775949921532744497113687032042128199248151352300168988305834273283468040237216808 : Int) * 1 * 38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) = N3.frac (-670431752350712615432172034967681032180080775949921532744497113687032042128199248151352300168988305834273283468040237216808) (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5579144241343274792389117248957934700598338503098701082949040486840452502030369501622962436961763913195631795350290439479085591465875015923528851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1184297021 : Int) * (7612505899312259159344359617298121033067778317958327122576483015935211889072320314470586746533010944549030641 : Int) * (5579144241343274792389117248957934700598338503098701082949040486840452502030369501622962436961763913195631795350290439479085591465875015923528851 : Int) = (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * 136254656451 * 40946448265785696339945757153740113103082125087957821186529311201781854339177614559122722902015296155360248601580398985898328852892401 := rfl
  have hBridge32 : ((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) = N3.frac (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461) (5579144241343274792389117248957934700598338503098701082949040486840452502030369501622962436961763913195631795350290439479085591465875015923528851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (136254656451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1184297021 : Int) * (-1184297021 : Int) * (18565331404580035915401 : Int) = (1402559433949474441 : Int) * 136254656451 * 136254656451 := rfl
  have hBridge37 : (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) = N3.frac (1402559433949474441) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082P06LogY ^ 2) = (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogY) := pow_two q11EdgeS002G024082P06LogY
  have hBridge39 : (q11EdgeS002G024082P06LogY ^ 2) = N3.frac (1402559433949474441) (18565331404580035915401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18565331404580035915401 - (1402559433949474441 : Int) * 1) * (18565331404580035915401 : Int) = (18563928845146086440960 : Int) * 1 * 18565331404580035915401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2)) = N3.frac (18563928845146086440960) (18565331404580035915401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5579144241343274792389117248957934700598338503098701082949040486840452502030369501622962436961763913195631795350290439479085591465875015923528851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18565331404580035915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5578722752428343251811142196206741211989634955248282475658530848197059188905534426704022778762103438113856213608708380051724275354847591488552960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18563928845146086440960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * 18565331404580035915401 * (5578722752428343251811142196206741211989634955248282475658530848197059188905534426704022778762103438113856213608708380051724275354847591488552960 : Int) = (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * 5579144241343274792389117248957934700598338503098701082949040486840452502030369501622962436961763913195631795350290439479085591465875015923528851 * (18563928845146086440960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))) = N3.frac (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461) (5578722752428343251811142196206741211989634955248282475658530848197059188905534426704022778762103438113856213608708380051724275354847591488552960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5578722752428343251811142196206741211989634955248282475658530848197059188905534426704022778762103438113856213608708380051724275354847591488552960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * (2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 : Int) = (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * 1 * 5578722752428343251811142196206741211989634955248282475658530848197059188905534426704022778762103438113856213608708380051724275354847591488552960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2)))) = N3.frac (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461) (2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G024082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G024082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G024082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1080562875441 : Int) * 68719476736 - (67535179715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G024082P06LogUp - q11EdgeS002G024082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080562875440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (67535179715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1080562875440 : Int) = (1 : Int) * 1099511627776 * (67535179715 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082P06LogUp - q11EdgeS002G024082P06LogDown) / q11EdgeS002G024082P06LogDown) = N3.frac (1) (1080562875440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-670431752350712615432172034967681032180080775949921532744497113687032042128199248151352300168988305834273283468040237216808 : Int) * 2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 - (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * 38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545) * (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) = (-3733754203849569439960255384385183057608867464255409764022396598801306218675635500135219783969964421500321364292549690024655490071965881183072201 : Int) * 38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 * 2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) = N3.frac (-3733754203849569439960255384385183057608867464255409764022396598801306218675635500135219783969964421500321364292549690024655490071965881183072201) (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3733754203849569439960255384385183057608867464255409764022396598801306218675635500135219783969964421500321364292549690024655490071965881183072201 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960) * (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 : Int) = (13841721511320724609451763761219260709529727430813212886692872324252721935105125777973948552527522314518441530023894126980985311681681830972748074510205307753607 : Int) * 214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogK : Rat) * L2.lo)) = N3.frac (13841721511320724609451763761219260709529727430813212886692872324252721935105125777973948552527522314518441530023894126980985311681681830972748074510205307753607) (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-670431752350712615432172034967681032180080775949921532744497113687032042128199248151352300168988305834273283468040237216808 : Int) * 2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 + (9015468058900434471191489407918864808359612353046437613410830680429166969232131401985299076041126939789813176574020461 : Int) * 38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545) * (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) = (-3733754203849569439960253996003101986941958900766040944517216111421003849524243034867294997878251159752085458556491979691106762440736688783921207 : Int) * 38565978814815017537050618357243407783281640489613070725371029085565123900093290435119825332938262661028445470117774393709545 * 2789361376214171625905571098103370605994817477624141237829265424098529594452767213352011389381051719056928106804354190025862137677423795744276480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) = N3.frac (-3733754203849569439960253996003101986941958900766040944517216111421003849524243034867294997878251159752085458556491979691106762440736688783921207) (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080562875440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3733754203849569439960253996003101986941958900766040944517216111421003849524243034867294997878251159752085458556491979691106762440736688783921207 : Int) * 1080562875440 + (1 : Int) * 214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960) * (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) = (-3733754203650801898662822787269543337972833683397097142765075031669479568658202643472388613356808048176642878897081851267256538893590220106272823 : Int) * 214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 * 1080562875440 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogUp - q11EdgeS002G024082P06LogDown) / q11EdgeS002G024082P06LogDown)) = N3.frac (-3733754203650801898662822787269543337972833683397097142765075031669479568658202643472388613356808048176642878897081851267256538893590220106272823) (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3733754203650801898662822787269543337972833683397097142765075031669479568658202643472388613356808048176642878897081851267256538893590220106272823 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960) * (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 : Int) = (13841721511339680559379304866783772097815437074693320018452413121763716419561215398022320625642491515487353975319019022184078117105638791050872193563203052530553 : Int) * 214780825968491215194728974553959536661600945777058875312853437655586778772863075428104876982340982367383464223935272631991384601161632272309288960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogUp - q11EdgeS002G024082P06LogDown) / q11EdgeS002G024082P06LogDown)) + ((q11EdgeS002G024082P06LogK : Rat) * L2.hi)) = N3.frac (13841721511339680559379304866783772097815437074693320018452413121763716419561215398022320625642491515487353975319019022184078117105638791050872193563203052530553) (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743009452506 : Int) * 20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 ≤ (13841721511320724609451763761219260709529727430813212886692872324252721935105125777973948552527522314518441530023894126980985311681681830972748074510205307753607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16534027106715422032320688648280663729213762071838559705229178831419139618253743440653457860458342924945642123910421702123618204916035986509571852123466505388032 rfl
  have hInt115 : (13841721511320724609451763761219260709529727430813212886692872324252721935105125777973948552527522314518441530023894126980985311681681830972748074510205307753607 : Int) * 1099511627776 < ((743009452506 : Int)+1) * 20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3949068631551638742933463130318077483783764647927949857535316794609567768989820729049537152048235746260208880111725727532542588499189259186428147876533494611967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogK : Rat) * L2.lo))) = N3.frac (743009452506) 1099511627776 := root129_rdn_cert (743009452506 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743009452508 : Int)-1) * 20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 < (13841721511339680559379304866783772097815437074693320018452413121763716419561215398022320625642491515487353975319019022184078117105638791050872193563203052530553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16893218729319431489453104781792111218134104378271259432059438066263460366133121240489935797386763352607117361862258873756816373963709009341137824280365003440127 rfl
  have hInt119 : (13841721511339680559379304866783772097815437074693320018452413121763716419561215398022320625642491515487353975319019022184078117105638791050872193563203052530553 : Int) * 1099511627776 ≤ (743009452508 : Int) * 20483095738267060775254151778598741212997526719766509562764495626028707387243564169702995012506578671205851004022147429656160793415225245696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3589877008947629285801046996806629994863422341495250130705057559765247021110442929213059215119815318598733642159888555899344419451516236354862175719634996559872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogUp - q11EdgeS002G024082P06LogDown) / q11EdgeS002G024082P06LogDown)) + ((q11EdgeS002G024082P06LogK : Rat) * L2.hi))) = N3.frac (743009452508) 1099511627776 := root129_rup_cert (743009452508 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082P06LogPositive.lo = N3.frac (371504726253) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G024082P06LogPositive.hi = N3.frac (185752363127) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743009452506 : Int) * 549755813888 = (371504726253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogK : Rat) * L2.lo))) = q11EdgeS002G024082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743009452508 : Int) * 274877906944 = (185752363127 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082P06LogY * q11EdgeS002G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P06LogY) * q11EdgeS002G024082P06LogP6) / ((1 : Rat) - (q11EdgeS002G024082P06LogY ^ 2))))) + ((q11EdgeS002G024082P06LogUp - q11EdgeS002G024082P06LogDown) / q11EdgeS002G024082P06LogDown)) + ((q11EdgeS002G024082P06LogK : Rat) * L2.hi))) = q11EdgeS002G024082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082P06LogValue : QI := ⟨((371504726253 : Rat) / 549755813888), ((185752363127 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082P06LogValue_exact : logI q11EdgeS002G024082P06LogArgument = q11EdgeS002G024082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P06LogArgument q11EdgeS002G024082P06LogK q11EdgeS002G024082P06LogPositive q11EdgeS002G024082P06LogValue q11EdgeS002G024082P06LogK_exact q11EdgeS002G024082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P06LogArgument = N3.frac (4977440864591723697534179642092081048401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (4977440864591723697534179642092081048401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4977440864591723697534179642092081048400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P06LogPositive.lo = N3.frac (371504726253) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G024082P06LogPositive.hi = N3.frac (185752363127) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G024082P06LogValue.lo = N3.frac (371504726253) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G024082P06LogValue.hi = N3.frac (185752363127) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371504726253 : Int) * 549755813888 = (371504726253 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G024082P06LogPositive.lo = q11EdgeS002G024082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185752363127 : Int) * 274877906944 = (185752363127 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G024082P06LogPositive.hi = q11EdgeS002G024082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P06AtanMagnitude : Rat := ((23316320618630568067 : Rat) / 3065644755000000000)
def q11EdgeS002G024082P06AtanReduced : Rat := ((3065644755000000000 : Rat) / 23316320618630568067)
def q11EdgeS002G024082P06AtanRatio : Rat := ((-11053741598630568067 : Rat) / 96330927229522272268)
def q11EdgeS002G024082P06AtanDown : Rat := ((-31541576957 : Rat) / 274877906944)
def q11EdgeS002G024082P06AtanUp : Rat := ((-126166307827 : Rat) / 1099511627776)
def q11EdgeS002G024082P06AtanIndex : Nat := 1
theorem q11EdgeS002G024082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P06AtanArgument = q11EdgeS002G024082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P06AtanArgument = N3.frac (23316320618630568067) (3065644755000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt5 : (0 : Int) * 3065644755000000000 ≤ (23316320618630568067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23316320618630568067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P06AtanMagnitude = N3.frac (23316320618630568067) (3065644755000000000) := rfl
  have hInt8 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23316320618630568067 : Int) * 3065644755000000000 = (23316320618630568067 : Int) * 3065644755000000000 := rfl
  have hBridge11 : q11EdgeS002G024082P06AtanArgument = q11EdgeS002G024082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P06AtanMagnitude = q11EdgeS002G024082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P06AtanMagnitude = N3.frac (23316320618630568067) (3065644755000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt5 : (1 : Int) * 3065644755000000000 < (23316320618630568067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20250675863630568066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3065644755000000000 * (23316320618630568067 : Int) = (3065644755000000000 : Int) * 1 * (23316320618630568067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P06AtanMagnitude) = N3.frac (3065644755000000000) (23316320618630568067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P06AtanReduced = N3.frac (3065644755000000000) (23316320618630568067) := rfl
  have hInt14 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3065644755000000000 : Int) * 23316320618630568067 = (3065644755000000000 : Int) * 23316320618630568067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P06AtanMagnitude) = q11EdgeS002G024082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P06AtanIndex_exact : atIdx q11EdgeS002G024082P06AtanReduced = q11EdgeS002G024082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P06AtanReduced = N3.frac (3065644755000000000) (23316320618630568067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (23316320618630568067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23316320618630568066 rfl
  have hInt12 : (1 : Int) * 23316320618630568067 ≤ (3065644755000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1208837421369431933 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G024082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (23316320618630568067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23316320618630568066 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3065644755000000000 : Int) * 8 < (3 : Int) * 23316320618630568067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45423803815891704200 rfl
  have hBridge25 : q11EdgeS002G024082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G024082P06AtanIndex]
theorem q11EdgeS002G024082P06AtanRatio_exact : (q11EdgeS002G024082P06AtanReduced - (q11EdgeS002G024082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P06AtanReduced * ((q11EdgeS002G024082P06AtanIndex : Rat) / 4)) = q11EdgeS002G024082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P06AtanReduced = N3.frac (3065644755000000000) (23316320618630568067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G024082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G024082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G024082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93265282474522272268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3065644755000000000 : Int) * 4 - (1 : Int) * 23316320618630568067) * (93265282474522272268 : Int) = (-11053741598630568067 : Int) * 23316320618630568067 * 4 := rfl
  have hBridge16 : (q11EdgeS002G024082P06AtanReduced - ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11053741598630568067) (93265282474522272268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3065644755000000000 : Int) * (1 : Int) * (23316320618630568067 : Int) = (766411188750000000 : Int) * 23316320618630568067 * 4 := rfl
  have hBridge22 : (q11EdgeS002G024082P06AtanReduced * ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (766411188750000000) (23316320618630568067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 23316320618630568067 + (766411188750000000 : Int) * 1) * (23316320618630568067 : Int) = (24082731807380568067 : Int) * 1 * 23316320618630568067 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P06AtanReduced * ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24082731807380568067) (23316320618630568067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93265282474522272268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23316320618630568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96330927229522272268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24082731807380568067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-11053741598630568067 : Int) * 23316320618630568067 * (96330927229522272268 : Int) = (-11053741598630568067 : Int) * 93265282474522272268 * (24082731807380568067 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P06AtanReduced - ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P06AtanReduced * ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11053741598630568067) (96330927229522272268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P06AtanRatio = N3.frac (-11053741598630568067) (96330927229522272268) := rfl
  have hInt35 : (96330927229522272268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (96330927229522272268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-11053741598630568067 : Int) * 96330927229522272268 = (-11053741598630568067 : Int) * 96330927229522272268 := rfl
  have hBridge38 : ((q11EdgeS002G024082P06AtanReduced - ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P06AtanReduced * ((q11EdgeS002G024082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P06AtanDown_exact : rdn q11EdgeS002G024082P06AtanRatio = q11EdgeS002G024082P06AtanDown := by
  have hBridge1 : q11EdgeS002G024082P06AtanRatio = N3.frac (-11053741598630568067) (96330927229522272268) := rfl
  have hInt2 : 0 < (96330927229522272268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126166307828 : Int) * 96330927229522272268 ≤ (-11053741598630568067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70993864527779884912 rfl
  have hInt4 : (-11053741598630568067 : Int) * 1099511627776 < ((-126166307828 : Int)+1) * 96330927229522272268 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25337062701742387355 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P06AtanRatio) = N3.frac (-126166307828) 1099511627776 := root129_rdn_cert (-126166307828 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126166307828 : Int) * 274877906944 = (-31541576957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P06AtanRatio) = q11EdgeS002G024082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P06AtanUp_exact : rup q11EdgeS002G024082P06AtanRatio = q11EdgeS002G024082P06AtanUp := by
  have hBridge1 : q11EdgeS002G024082P06AtanRatio = N3.frac (-11053741598630568067) (96330927229522272268) := rfl
  have hInt2 : 0 < (96330927229522272268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126166307827 : Int)-1) * 96330927229522272268 < (-11053741598630568067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70993864527779884911 rfl
  have hInt4 : (-11053741598630568067 : Int) * 1099511627776 ≤ (-126166307827 : Int) * 96330927229522272268 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25337062701742387356 rfl
  have hBridge5 : (rup q11EdgeS002G024082P06AtanRatio) = N3.frac (-126166307827) 1099511627776 := root129_rup_cert (-126166307827 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P06AtanUp = N3.frac (-126166307827) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126166307827 : Int) * 1099511627776 = (-126166307827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P06AtanRatio) = q11EdgeS002G024082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P06AtanH0 : Rat := ((772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743 : Rat) / (315 * 2 ^ 380))
def q11EdgeS002G024082P06AtanH1 : Rat := ((3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353 : Rat) / (315 * 2 ^ 304))
def q11EdgeS002G024082P06AtanH2 : Rat := ((26922628569316269390475655914027344964568809064683484094418617139123223 : Rat) / (315 * 2 ^ 228))
def q11EdgeS002G024082P06AtanH3 : Rat := ((50860393278529211306064674565119951904383650349 : Rat) / (63 * 2 ^ 152))
def q11EdgeS002G024082P06AtanH4 : Rat := ((74743878299331670653805 : Rat) / (9 * 2 ^ 76))
def q11EdgeS002G024082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P06AtanP1 : Rat := ((994871076934353379849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G024082P06AtanP2 : Rat := ((989768459720520081622238933483249679262801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G024082P06AtanP3 : Rat := ((984692013437809978490931429487389334727549149891019321048697049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G024082P06AtanP4 : Rat := ((979641603857530783250744486667956929608964236021004812441447294170266038850822365601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G024082P06AtanP5 : Rat := ((974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G024082P06AtanP6 : Rat := ((969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G024082P06AtanH6_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 6 0 = q11EdgeS002G024082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P06AtanH5_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 5 1 = q11EdgeS002G024082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-994871076934353379849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH6)) = q11EdgeS002G024082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P06AtanDown ^ 2) 5 0 q11EdgeS002G024082P06AtanH6 q11EdgeS002G024082P06AtanH5 q11EdgeS002G024082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abdc52cac00111d7 : q11EdgeS002G024082P06AtanH4 = N3.frac (74743878299331670653805) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanH4_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 4 2 = q11EdgeS002G024082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH4 = N3.frac (74743878299331670653805) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_abdc52cac00111d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-994871076934353379849 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-90442825175850307259 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH5) = N3.frac (-90442825175850307259) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-90442825175850307259 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (74743878299331670653805 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH5)) = N3.frac (74743878299331670653805) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (74743878299331670653805 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (74743878299331670653805 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH5)) = q11EdgeS002G024082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P06AtanDown ^ 2) 4 1 q11EdgeS002G024082P06AtanH5 q11EdgeS002G024082P06AtanH4 q11EdgeS002G024082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_014c9f6c5f8647cb : q11EdgeS002G024082P06AtanH3 = N3.frac (50860393278529211306064674565119951904383650349) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanH3_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 3 3 = q11EdgeS002G024082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH3 = N3.frac (50860393278529211306064674565119951904383650349) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_014c9f6c5f8647cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P06AtanH4 = N3.frac (74743878299331670653805) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_abdc52cac00111d7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-994871076934353379849 : Int) * (74743878299331670653805 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-74360522697906344576231476437410429342175445 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH4) = N3.frac (-74360522697906344576231476437410429342175445) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-74360522697906344576231476437410429342175445 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (50860393278529211306064674565119951904383650349 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH4)) = N3.frac (50860393278529211306064674565119951904383650349) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (50860393278529211306064674565119951904383650349 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (50860393278529211306064674565119951904383650349 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH4)) = q11EdgeS002G024082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P06AtanDown ^ 2) 3 2 q11EdgeS002G024082P06AtanH4 q11EdgeS002G024082P06AtanH3 q11EdgeS002G024082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3df5a90d03a5e074 : q11EdgeS002G024082P06AtanH2 = N3.frac (26922628569316269390475655914027344964568809064683484094418617139123223) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanH2_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 2 4 = q11EdgeS002G024082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH2 = N3.frac (26922628569316269390475655914027344964568809064683484094418617139123223) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3df5a90d03a5e074
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P06AtanH3 = N3.frac (50860393278529211306064674565119951904383650349) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_014c9f6c5f8647cb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-994871076934353379849 : Int) * (50860393278529211306064674565119951904383650349 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-50599534234315104509739058737688550891486502647482593306764398417301 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH3) = N3.frac (-50599534234315104509739058737688550891486502647482593306764398417301) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-50599534234315104509739058737688550891486502647482593306764398417301 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (26922628569316269390475655914027344964568809064683484094418617139123223 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH3)) = N3.frac (26922628569316269390475655914027344964568809064683484094418617139123223) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (26922628569316269390475655914027344964568809064683484094418617139123223 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (26922628569316269390475655914027344964568809064683484094418617139123223 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH3)) = q11EdgeS002G024082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P06AtanDown ^ 2) 2 3 q11EdgeS002G024082P06AtanH3 q11EdgeS002G024082P06AtanH2 q11EdgeS002G024082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_effd8877d2b66abe : q11EdgeS002G024082P06AtanH1 = N3.frac (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanH1_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 1 5 = q11EdgeS002G024082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH1 = N3.frac (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_effd8877d2b66abe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P06AtanH2 = N3.frac (26922628569316269390475655914027344964568809064683484094418617139123223) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3df5a90d03a5e074
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-994871076934353379849 : Int) * (26922628569316269390475655914027344964568809064683484094418617139123223 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-26784544478659266510968283631008860411350368087272929322954897052660630523206450458536133327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH2) = N3.frac (-26784544478659266510968283631008860411350368087272929322954897052660630523206450458536133327) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-26784544478659266510968283631008860411350368087272929322954897052660630523206450458536133327 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH2)) = N3.frac (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH2)) = q11EdgeS002G024082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P06AtanDown ^ 2) 1 4 q11EdgeS002G024082P06AtanH2 q11EdgeS002G024082P06AtanH1 q11EdgeS002G024082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_378c1c0b8580f850 : q11EdgeS002G024082P06AtanH0 = N3.frac (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanH0_exact : hsum (-q11EdgeS002G024082P06AtanDown ^ 2) 0 6 = q11EdgeS002G024082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge8 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (-994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P06AtanH0 = N3.frac (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_378c1c0b8580f850
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P06AtanH1 = N3.frac (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_effd8877d2b66abe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-994871076934353379849 : Int) * (3395435895763277358420020472896746450155116533271499971745761057862699953079199215929571458353 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-3378020966279572592124798487269777685163851497659232920207360761821322411937831794518332599172724150286289492928697 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH1) = N3.frac (-3378020966279572592124798487269777685163851497659232920207360761821322411937831794518332599172724150286289492928697) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-3378020966279572592124798487269777685163851497659232920207360761821322411937831794518332599172724150286289492928697 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH1)) = N3.frac (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P06AtanDown ^ 2)) * q11EdgeS002G024082P06AtanH1)) = q11EdgeS002G024082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P06AtanDown ^ 2) 0 5 q11EdgeS002G024082P06AtanH1 q11EdgeS002G024082P06AtanH0 q11EdgeS002G024082P06AtanH1_exact hBridge33
theorem q11EdgeS002G024082P06AtanP0_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d24d416e7691bca8 : q11EdgeS002G024082P06AtanP1 = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanP1_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP1 = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d24d416e7691bca8
  have hBridge2 : q11EdgeS002G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge10 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (994871076934353379849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06AtanP0 * (q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994871076934353379849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (994871076934353379849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P06AtanP0 * (q11EdgeS002G024082P06AtanDown ^ 2)) = q11EdgeS002G024082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06AtanDown ^ 2) 0 q11EdgeS002G024082P06AtanP0 q11EdgeS002G024082P06AtanP1 q11EdgeS002G024082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9deb41f137793800 : q11EdgeS002G024082P06AtanP2 = N3.frac (989768459720520081622238933483249679262801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanP2_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP2 = N3.frac (989768459720520081622238933483249679262801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9deb41f137793800
  have hBridge2 : q11EdgeS002G024082P06AtanP1 = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d24d416e7691bca8
  have hBridge3 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge10 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994871076934353379849 : Int) * (994871076934353379849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (989768459720520081622238933483249679262801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06AtanP1 * (q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (989768459720520081622238933483249679262801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (989768459720520081622238933483249679262801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (989768459720520081622238933483249679262801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P06AtanP1 * (q11EdgeS002G024082P06AtanDown ^ 2)) = q11EdgeS002G024082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06AtanDown ^ 2) 1 q11EdgeS002G024082P06AtanP1 q11EdgeS002G024082P06AtanP2 q11EdgeS002G024082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d19744a93394d4a : q11EdgeS002G024082P06AtanP3 = N3.frac (984692013437809978490931429487389334727549149891019321048697049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanP3_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP3 = N3.frac (984692013437809978490931429487389334727549149891019321048697049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d19744a93394d4a
  have hBridge2 : q11EdgeS002G024082P06AtanP2 = N3.frac (989768459720520081622238933483249679262801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9deb41f137793800
  have hBridge3 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge10 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (989768459720520081622238933483249679262801 : Int) * (994871076934353379849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (984692013437809978490931429487389334727549149891019321048697049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06AtanP2 * (q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (984692013437809978490931429487389334727549149891019321048697049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (984692013437809978490931429487389334727549149891019321048697049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (984692013437809978490931429487389334727549149891019321048697049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P06AtanP2 * (q11EdgeS002G024082P06AtanDown ^ 2)) = q11EdgeS002G024082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06AtanDown ^ 2) 2 q11EdgeS002G024082P06AtanP2 q11EdgeS002G024082P06AtanP3 q11EdgeS002G024082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83c497657e9aa9a0 : q11EdgeS002G024082P06AtanP4 = N3.frac (979641603857530783250744486667956929608964236021004812441447294170266038850822365601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanP4_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP4 = N3.frac (979641603857530783250744486667956929608964236021004812441447294170266038850822365601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_83c497657e9aa9a0
  have hBridge2 : q11EdgeS002G024082P06AtanP3 = N3.frac (984692013437809978490931429487389334727549149891019321048697049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d19744a93394d4a
  have hBridge3 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge10 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (984692013437809978490931429487389334727549149891019321048697049 : Int) * (994871076934353379849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (979641603857530783250744486667956929608964236021004812441447294170266038850822365601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06AtanP3 * (q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (979641603857530783250744486667956929608964236021004812441447294170266038850822365601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979641603857530783250744486667956929608964236021004812441447294170266038850822365601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (979641603857530783250744486667956929608964236021004812441447294170266038850822365601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P06AtanP3 * (q11EdgeS002G024082P06AtanDown ^ 2)) = q11EdgeS002G024082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06AtanDown ^ 2) 3 q11EdgeS002G024082P06AtanP3 q11EdgeS002G024082P06AtanP4 q11EdgeS002G024082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a17fef0d539ecaf : q11EdgeS002G024082P06AtanP5 = N3.frac (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanP5_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP5 = N3.frac (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3a17fef0d539ecaf
  have hBridge2 : q11EdgeS002G024082P06AtanP4 = N3.frac (979641603857530783250744486667956929608964236021004812441447294170266038850822365601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_83c497657e9aa9a0
  have hBridge3 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge10 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979641603857530783250744486667956929608964236021004812441447294170266038850822365601 : Int) * (994871076934353379849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06AtanP4 * (q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P06AtanP4 * (q11EdgeS002G024082P06AtanDown ^ 2)) = q11EdgeS002G024082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06AtanDown ^ 2) 4 q11EdgeS002G024082P06AtanP4 q11EdgeS002G024082P06AtanP5 q11EdgeS002G024082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40d78d6cab3b2873 : q11EdgeS002G024082P06AtanP6 = N3.frac (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanP6_exact : (q11EdgeS002G024082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P06AtanP6 = N3.frac (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_40d78d6cab3b2873
  have hBridge2 : q11EdgeS002G024082P06AtanP5 = N3.frac (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3a17fef0d539ecaf
  have hBridge3 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31541576957 : Int) * (-31541576957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (994871076934353379849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P06AtanDown ^ 2) = (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanDown) := pow_two q11EdgeS002G024082P06AtanDown
  have hBridge10 : (q11EdgeS002G024082P06AtanDown ^ 2) = N3.frac (994871076934353379849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (974617097439438844640769988854311315645434586123431332209190854410221705998959277830099277888415904174249 : Int) * (994871076934353379849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P06AtanP5 * (q11EdgeS002G024082P06AtanDown ^ 2)) = N3.frac (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P06AtanP5 * (q11EdgeS002G024082P06AtanDown ^ 2)) = q11EdgeS002G024082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P06AtanDown ^ 2) 5 q11EdgeS002G024082P06AtanP5 q11EdgeS002G024082P06AtanP6 q11EdgeS002G024082P06AtanP5_exact hBridge19
def q11EdgeS002G024082P06AtanSeries : QI := ⟨((-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623 : Rat) / (4095 * 2 ^ 494)), ((-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS002G024082P06AtanShifted : QI := ⟨((2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881 : Rat) / (390529632568359375 * 2 ^ 494)), ((2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS002G024082P06AtanPositive : QI := ⟨((28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313 : Rat) / (390529632568359375 * 2 ^ 494)), ((28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS002G024082P06AtanValue : QI := ⟨((197921104375 : Rat) / 137438953472), ((791684417501 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_076d39607634c6e4 : q11EdgeS002G024082P06AtanSeries.lo = N3.frac (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b55bc44958bba39e : q11EdgeS002G024082P06AtanSeries.hi = N3.frac (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanSeries_exact : atser q11EdgeS002G024082P06AtanRatio = q11EdgeS002G024082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P06AtanRatio q11EdgeS002G024082P06AtanDown q11EdgeS002G024082P06AtanUp q11EdgeS002G024082P06AtanH0 q11EdgeS002G024082P06AtanP6 q11EdgeS002G024082P06AtanSeries
    q11EdgeS002G024082P06AtanDown_exact q11EdgeS002G024082P06AtanUp_exact q11EdgeS002G024082P06AtanH0_exact q11EdgeS002G024082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P06AtanDown = N3.frac (-31541576957) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G024082P06AtanUp = N3.frac (-126166307827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P06AtanH0 = N3.frac (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_378c1c0b8580f850
  have hBridge7 : q11EdgeS002G024082P06AtanP6 = N3.frac (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_40d78d6cab3b2873
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31541576957 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31541576956 rfl
  have hBridge11 : q11EdgeS002G024082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-31541576957 : Int) * (772348976025236736899618803484307619102343515389629248355024665634266324964413502117700034293874052528094199066236743 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (-24361104664960152511062888074064548509778011249711904776688076148736404505098618763415318103521767581480343584392983769715531051 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanH0) = N3.frac (-24361104664960152511062888074064548509778011249711904776688076148736404505098618763415318103521767581480343584392983769715531051) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G024082P06AtanDown) = N3.frac (31541576957) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31541576957) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31541576957 : Int) * (969618361328208147255121520360039765182980978212790476737939702359378824765431010148564213896740813599603666071738860581308401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) = N3.frac (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) / (13 : Rat)) = N3.frac (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-24361104664960152511062888074064548509778011249711904776688076148736404505098618763415318103521767581480343584392983769715531051 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanH0) - (((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) / (13 : Rat))) = N3.frac (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-24361104664960152511062888074064548509778011249711904776688076148736404505098618763415318103521767581480343584392983769715531051 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (30583292162753910011561803746823036601099203710965871143746443443594021672055059679875186155680259223634691218101081153832832685892115757 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-23928749344331700151433666037315060719402883683541808099048739732727145943666765241217776726849619516688669287044534010844192613549973346787163826231713 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanH0) + (((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) / (13 : Rat))) = N3.frac (-23928749344331700151433666037315060719402883683541808099048739732727145943666765241217776726849619516688669287044534010844192613549973346787163826231713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-126166307827 : Int) * 274877906944 - (-31541576957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G024082P06AtanUp - q11EdgeS002G024082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-23928749344331700151433666037315060719402883683541808099048739732727145943666765241217776726849619516688669287044534010844192613549973346787163826231713 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanH0) + (((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P06AtanUp - q11EdgeS002G024082P06AtanDown)) = N3.frac (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G024082P06AtanSeries.lo = N3.frac (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_076d39607634c6e4
  have hBridge53 : q11EdgeS002G024082P06AtanSeries.hi = N3.frac (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b55bc44958bba39e
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanH0) - (((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) / (13 : Rat))) = q11EdgeS002G024082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G024082P06AtanDown * q11EdgeS002G024082P06AtanH0) + (((-q11EdgeS002G024082P06AtanDown) * q11EdgeS002G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P06AtanUp - q11EdgeS002G024082P06AtanDown)) = q11EdgeS002G024082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_69bb4066994a52db : q11EdgeS002G024082P06AtanShifted.lo = N3.frac (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a6adf355d71663c : q11EdgeS002G024082P06AtanShifted.hi = N3.frac (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanShifted_exact : atanS q11EdgeS002G024082P06AtanReduced = q11EdgeS002G024082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P06AtanReduced q11EdgeS002G024082P06AtanRatio q11EdgeS002G024082P06AtanIndex q11EdgeS002G024082P06AtanSeries q11EdgeS002G024082P06AtanShifted
    q11EdgeS002G024082P06AtanIndex_exact q11EdgeS002G024082P06AtanRatio_exact q11EdgeS002G024082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G024082P06AtanSeries.lo = N3.frac (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_076d39607634c6e4
  have hBridge9 : q11EdgeS002G024082P06AtanSeries.hi = N3.frac (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b55bc44958bba39e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-23928749344350967625496201000622344655763382196600500597386648231547706203036229474871171414447940883966747850355423866311596294676888031379275859158623 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G024082P06AtanSeries.lo) = N3.frac (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-23928749344141210258570273383439893935831595455178405771239807415488572992265503296589017399104291366117606131782369369181622373637152598392336497187233 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G024082P06AtanSeries.hi) = N3.frac (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G024082P06AtanShifted.lo = N3.frac (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69bb4066994a52db
  have hBridge21 : q11EdgeS002G024082P06AtanShifted.hi = N3.frac (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a6adf355d71663c
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G024082P06AtanSeries.lo) = q11EdgeS002G024082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G024082P06AtanSeries.hi) = q11EdgeS002G024082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G024082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d5295b7a229a7f90 : q11EdgeS002G024082P06AtanPositive.lo = N3.frac (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5294fe1cbeb61575 : q11EdgeS002G024082P06AtanPositive.hi = N3.frac (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P06AtanPositive_exact : atanP q11EdgeS002G024082P06AtanMagnitude = q11EdgeS002G024082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P06AtanMagnitude q11EdgeS002G024082P06AtanReduced q11EdgeS002G024082P06AtanShifted q11EdgeS002G024082P06AtanPositive
    q11EdgeS002G024082P06AtanReduced_exact q11EdgeS002G024082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P06AtanMagnitude = N3.frac (23316320618630568067) (3065644755000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt7 : (1 : Int) * 3065644755000000000 < (23316320618630568067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20250675863630568066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P06AtanShifted.lo = N3.frac (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69bb4066994a52db
  have hBridge24 : q11EdgeS002G024082P06AtanShifted.hi = N3.frac (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a6adf355d71663c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (2611257125823279365902418547467806008087985537763734539642745312474556609823950488345638313818619243780758067694466962692285906828413192963538686938398221236766343727 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P06AtanShifted.hi) = N3.frac (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (2611257125803275344511044024158416881800521671488137763142323385223817830941931815350718905296746702849594261904482732198704473398772982256455925863378740398725692881 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P06AtanShifted.lo) = N3.frac (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P06AtanPositive.lo = N3.frac (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5295b7a229a7f90
  have hBridge46 : q11EdgeS002G024082P06AtanPositive.hi = N3.frac (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5294fe1cbeb61575
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P06AtanShifted.hi) = q11EdgeS002G024082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P06AtanShifted.lo) = q11EdgeS002G024082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P06AtanValue_exact : atanI q11EdgeS002G024082P06AtanArgument = q11EdgeS002G024082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P06AtanArgument q11EdgeS002G024082P06AtanMagnitude q11EdgeS002G024082P06AtanPositive q11EdgeS002G024082P06AtanValue
    q11EdgeS002G024082P06AtanMagnitude_exact q11EdgeS002G024082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P06AtanArgument = N3.frac (23316320618630568067) (3065644755000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt7 : (0 : Int) * 3065644755000000000 ≤ (23316320618630568067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23316320618630568067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P06AtanPositive.lo = N3.frac (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5295b7a229a7f90
  have hBridge10 : q11EdgeS002G024082P06AtanPositive.hi = N3.frac (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5294fe1cbeb61575
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1583368835000 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17345271311823272449901612322126871177081161045361888544457163377822266848400564370905908296775077630340382778691876711348502233421505710909589643210695045743418277888 rfl
  have hInt13 : (28764320348982835570477762748655078819397739493801702124157979658105426757587573098448561883991704633291951224476010349582979135871774662734092840109700473152052559313 : Int) * 1099511627776 < ((1583368835000 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2629041678089209093079076202877841357357134883096012803618223731030697636704029714082612784545234278877572350905248477334090673463940427104876404789304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P06AtanPositive.lo) = N3.frac (1583368835000) 1099511627776 := root129_rdn_cert (1583368835000 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1583368835002 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19365612553816864343113286751157250689412547256757371249296325299660155188848509534038940534283219093350061589244610231448320523596494435068127030216503265247178522623 rfl
  have hInt17 : (28764320349002839591969008836914030353400106802702322463330593064998455043209968706987746114939100144648057635672596139622650344949400499384588565719147184680165540399 : Int) * 1099511627776 ≤ (1583368835002 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 608700436095617199867401773847461845025748671700530098779061809192809296256084550949580547037092815867893540352514957234272383288951702946339017783496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS002G024082P06AtanPositive.hi) = N3.frac (1583368835002) 1099511627776 := root129_rup_cert (1583368835002 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P06AtanValue.lo = N3.frac (197921104375) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G024082P06AtanValue.hi = N3.frac (791684417501) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1583368835000 : Int) * 137438953472 = (197921104375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P06AtanPositive.lo) = q11EdgeS002G024082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1583368835002 : Int) * 549755813888 = (791684417501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P06AtanPositive.hi) = q11EdgeS002G024082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P06 : EV := ⟨⟨((-180640498405 : Rat) / 274877906944), ((-361280996809 : Rat) / 549755813888)⟩, ⟨((371504726253 : Rat) / 1099511627776), ((185752363127 : Rat) / 549755813888)⟩, ⟨((197921104375 : Rat) / 137438953472), ((791684417501 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G024082P06AtU_exact : edge q11EdgeS002G024082P06U q11EdgeS002G024082Y = q11EdgeS002G024082P06 := by
  refine q11Edge082_exact q11EdgeS002G024082P06U q11EdgeS002G024082Y q11EdgeS002G024082P06LogArgument q11EdgeS002G024082P06AtanArgument q11EdgeS002G024082P06LogValue q11EdgeS002G024082P06AtanValue q11EdgeS002G024082P06
    q11EdgeS002G024082P06LogArgument_exact q11EdgeS002G024082P06AtanArgument_exact q11EdgeS002G024082P06LogValue_exact q11EdgeS002G024082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P06U = N3.frac (69948961855891704201) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (69948961855891704201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69948961855891704201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P06LogValue.lo = N3.frac (371504726253) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G024082P06LogValue.hi = N3.frac (185752363127) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371504726253 : Int) * (1099511627776 : Int) = (371504726253 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) = N3.frac (371504726253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185752363127 : Int) * (549755813888 : Int) = (185752363127 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) = N3.frac (185752363127) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P06AtanValue.lo = N3.frac (197921104375) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G024082P06AtanValue.hi = N3.frac (791684417501) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371504726253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728006901523 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) - (1 : Rat)) = N3.frac (-728006901523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (69948961855891704201 : Int) * (-728006901523 : Int) * (55330268185700972333493125120000 : Int) = (-50923326985458235217610052398123 : Int) * 50322585762570245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) - (1 : Rat))) = N3.frac (-50923326985458235217610052398123) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21613386010039442317770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (197921104375 : Int) * (21613386010039442317770752 : Int) = (5688335583103371591796875 : Int) * 10064517152514049 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.lo) = N3.frac (5688335583103371591796875) (21613386010039442317770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21613386010039442317770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-50923326985458235217610052398123 : Int) * 21613386010039442317770752 + (5688335583103371591796875 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (-36361187892713603942610052398123 : Int) * 55330268185700972333493125120000 * 21613386010039442317770752 := rfl
  have hBridge57 : ((q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.lo)) = N3.frac (-36361187892713603942610052398123) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185752363127 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364003450761 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) - (1 : Rat)) = N3.frac (-364003450761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (69948961855891704201 : Int) * (-364003450761 : Int) * (27665134092850486166746562560000 : Int) = (-25461663492694143127877080346961 : Int) * 50322585762570245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) - (1 : Rat))) = N3.frac (-25461663492694143127877080346961) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (791684417501 : Int) * (86453544040157769271083008 : Int) = (22753342332442226786765625 : Int) * 10064517152514049 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.hi) = N3.frac (22753342332442226786765625) (86453544040157769271083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25461663492694143127877080346961 : Int) * 86453544040157769271083008 + (22753342332442226786765625 : Int) * 27665134092850486166746562560000) * (27665134092850486166746562560000 : Int) = (-18180593946312630556112080346961 : Int) * 27665134092850486166746562560000 * 86453544040157769271083008 := rfl
  have hBridge77 : ((q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.hi)) = N3.frac (-18180593946312630556112080346961) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-722561993620 : Int) * 55330268185700972333493125120000 ≤ (-36361187892713603942610052398123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2837025742705986990429597335552 rfl
  have hInt80 : (-36361187892713603942610052398123 : Int) * 1099511627776 < ((-722561993620 : Int)+1) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52493242442994985343063527784447 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.lo))) = N3.frac (-722561993620) 1099511627776 := root129_rdn_cert (-722561993620 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27665134092850486166746562560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-722561993618 : Int)-1) * 27665134092850486166746562560000 < (-18180593946312630556112080346961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22320363398467938284116339851263 rfl
  have hInt84 : (-18180593946312630556112080346961 : Int) * 1099511627776 ≤ (-722561993618 : Int) * 27665134092850486166746562560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5344770694382547882630222708736 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.hi))) = N3.frac (-722561993618) 1099511627776 := root129_rup_cert (-722561993618 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P06.g.lo = N3.frac (-180640498405) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-722561993620 : Int) * 274877906944 = (-180640498405 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.lo))) = q11EdgeS002G024082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P06.g.hi = N3.frac (-361280996809) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-722561993618 : Int) * 549755813888 = (-361280996809 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P06AtanValue.hi))) = q11EdgeS002G024082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P06.l.lo = N3.frac (371504726253) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371504726253 : Int) * 1099511627776 = (371504726253 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.lo) = q11EdgeS002G024082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P06.l.hi = N3.frac (185752363127) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185752363127 : Int) * 549755813888 = (185752363127 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P06LogValue.hi) = q11EdgeS002G024082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P06.a.lo = N3.frac (197921104375) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (197921104375 : Int) * 137438953472 = (197921104375 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G024082P06AtanValue.lo = q11EdgeS002G024082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P06.a.hi = N3.frac (791684417501) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791684417501 : Int) * 549755813888 = (791684417501 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G024082P06AtanValue.hi = q11EdgeS002G024082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P06_exact : edge (q11EdgeS002G024082X - pinnedEdge 6) q11EdgeS002G024082Y = q11EdgeS002G024082P06 := by
  rw [q11EdgeS002G024082P06U_exact]
  exact q11EdgeS002G024082P06AtU_exact

end Li2Lean.P0.Q11Data
end
