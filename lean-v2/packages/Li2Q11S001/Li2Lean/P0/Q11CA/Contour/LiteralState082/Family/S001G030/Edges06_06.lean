/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P06U : Rat := ((280606079657975724561 : Rat) / 200585915790318445000)
def q11EdgeS001G030082P06LogArgument : Rat := ((79354292140220009210324466749572938642721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082P06AtanArgument : Rat := ((280606079657975724561 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082P06U_exact : q11EdgeS001G030082X - pinnedEdge 6 = q11EdgeS001G030082P06U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (32 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (280606079657975724561 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 6) = N3.frac (280606079657975724561) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P06U = N3.frac (280606079657975724561) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280606079657975724561 : Int) * 200585915790318445000 = (280606079657975724561 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 6) = q11EdgeS001G030082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P06LogArgument_exact : q11EdgeS001G030082P06U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P06LogArgument := by
  have hBridge1 : q11EdgeS001G030082P06U = N3.frac (280606079657975724561) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280606079657975724561 : Int) * (280606079657975724561 : Int) * (40234709613440722488007594507218025000000 : Int) = (78739771941018217725424466749572938642721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082P06U * q11EdgeS001G030082P06U) = N3.frac (78739771941018217725424466749572938642721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06U ^ 2) = (q11EdgeS001G030082P06U * q11EdgeS001G030082P06U) := pow_two q11EdgeS001G030082P06U
  have hBridge8 : (q11EdgeS001G030082P06U ^ 2) = N3.frac (78739771941018217725424466749572938642721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((78739771941018217725424466749572938642721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (79354292140220009210324466749572938642721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P06U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (79354292140220009210324466749572938642721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P06LogArgument = N3.frac (79354292140220009210324466749572938642721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79354292140220009210324466749572938642721 : Int) * 40234709613440722488007594507218025000000 = (79354292140220009210324466749572938642721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P06U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P06AtanArgument_exact : q11EdgeS001G030082P06U / q11EdgeS001G030082Y = q11EdgeS001G030082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P06U = N3.frac (280606079657975724561) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (280606079657975724561 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (280606079657975724561 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P06U / q11EdgeS001G030082Y) = N3.frac (280606079657975724561) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P06AtanArgument = N3.frac (280606079657975724561) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (280606079657975724561 : Int) * 24789517930000000000 = (280606079657975724561 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P06U / q11EdgeS001G030082Y) = q11EdgeS001G030082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P06LogK : Int := 1
def q11EdgeS001G030082P06LogDown : Rat := ((271068710823 : Rat) / 274877906944)
def q11EdgeS001G030082P06LogUp : Rat := ((1084274843293 : Rat) / 1099511627776)
def q11EdgeS001G030082P06LogY : Rat := ((-3809196121 : Rat) / 545946617767)
theorem q11EdgeS001G030082P06LogK_exact : logRed q11EdgeS001G030082P06LogArgument = q11EdgeS001G030082P06LogK := by
  have hBridge1 : q11EdgeS001G030082P06LogArgument = N3.frac (79354292140220009210324466749572938642721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17920540087914533684332264948239107067681 : Int) * 79354292140220009210324466749572938642721 + (-35344402559620799820645770282992617694577 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P06LogArgument.num = (79354292140220009210324466749572938642721 : Int) ∧ q11EdgeS001G030082P06LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (17920540087914533684332264948239107067681) (-35344402559620799820645770282992617694577) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79354292140220009210324466749572938642721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79354292140220009210324466749572938642721 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79354292140220009210324466749572938642721 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80469419226881444976015189014436050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79354292140220009210324466749572938642721 : Int) * 1 * (80469419226881444976015189014436050000000 : Int) = (79354292140220009210324466749572938642721 : Int) * 40234709613440722488007594507218025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P06LogArgument / pow2z (1 : Int)) = N3.frac (79354292140220009210324466749572938642721) (80469419226881444976015189014436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80469419226881444976015189014436050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80469419226881444976015189014436049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79354292140220009210324466749572938642721 : Int) * 3 ≤ (4 : Int) * 80469419226881444976015189014436050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83814800486865752273087355809025384071837 rfl
  have hBridge42 : (q11EdgeS001G030082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80469419226881444976015189014436050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80469419226881444976015189014436049999999 rfl
  have hInt45 : (2 : Int) * 80469419226881444976015189014436050000000 ≤ (79354292140220009210324466749572938642721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77124037966897137678943022219846715928163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79354292140220009210324466749572938642721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G030082P06LogDown_exact : rdn (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK) = q11EdgeS001G030082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogArgument = N3.frac (79354292140220009210324466749572938642721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80469419226881444976015189014436050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79354292140220009210324466749572938642721 : Int) * 1 * (80469419226881444976015189014436050000000 : Int) = (79354292140220009210324466749572938642721 : Int) * 40234709613440722488007594507218025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK) = N3.frac (79354292140220009210324466749572938642721) (80469419226881444976015189014436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80469419226881444976015189014436050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084274843292 : Int) * 80469419226881444976015189014436050000000 ≤ (79354292140220009210324466749572938642721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414620378177013702721480392462203818496 rfl
  have hInt18 : (79354292140220009210324466749572938642721 : Int) * 1099511627776 < ((1084274843292 : Int)+1) * 80469419226881444976015189014436050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54798848704431273293708621973846181503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK)) = N3.frac (1084274843292) 1099511627776 := root129_rdn_cert (1084274843292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P06LogDown = N3.frac (271068710823) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084274843292 : Int) * 274877906944 = (271068710823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK)) = q11EdgeS001G030082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P06LogUp_exact : rup (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK) = q11EdgeS001G030082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogArgument = N3.frac (79354292140220009210324466749572938642721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80469419226881444976015189014436050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79354292140220009210324466749572938642721 : Int) * 1 * (80469419226881444976015189014436050000000 : Int) = (79354292140220009210324466749572938642721 : Int) * 40234709613440722488007594507218025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK) = N3.frac (79354292140220009210324466749572938642721) (80469419226881444976015189014436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80469419226881444976015189014436050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084274843293 : Int)-1) * 80469419226881444976015189014436050000000 < (79354292140220009210324466749572938642721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80414620378177013702721480392462203818495 rfl
  have hInt18 : (79354292140220009210324466749572938642721 : Int) * 1099511627776 ≤ (1084274843293 : Int) * 80469419226881444976015189014436050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54798848704431273293708621973846181504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK)) = N3.frac (1084274843293) 1099511627776 := root129_rup_cert (1084274843293 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P06LogUp = N3.frac (1084274843293) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084274843293 : Int) * 1099511627776 = (1084274843293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P06LogArgument / pow2z q11EdgeS001G030082P06LogK)) = q11EdgeS001G030082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P06LogY_exact : logCoordinate q11EdgeS001G030082P06LogDown = q11EdgeS001G030082P06LogY := by
  have hBridge1 : q11EdgeS001G030082P06LogDown = N3.frac (271068710823) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271068710823 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3809196121 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P06LogDown - (1 : Rat)) = N3.frac (-3809196121) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271068710823 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (545946617767 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P06LogDown + (1 : Rat)) = N3.frac (545946617767) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3809196121 : Int) * 274877906944 * (545946617767 : Int) = (-3809196121 : Int) * 274877906944 * (545946617767 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P06LogDown - (1 : Rat)) / (q11EdgeS001G030082P06LogDown + (1 : Rat))) = N3.frac (-3809196121) (545946617767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P06LogDown = ((q11EdgeS001G030082P06LogDown - (1 : Rat)) / (q11EdgeS001G030082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P06LogDown = N3.frac (-3809196121) (545946617767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt23 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3809196121 : Int) * 545946617767 = (-3809196121 : Int) * 545946617767 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P06LogDown = q11EdgeS001G030082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P06LogH0 : Rat := ((8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892 : Rat) / 8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785)
def q11EdgeS001G030082P06LogH1 : Rat := ((9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827 : Rat) / 27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065)
def q11EdgeS001G030082P06LogH2 : Rat := ((18350563941654086605592246115098883670802157627994888799178567869638026592 : Rat) / 91749629206179352306661785622525163363101448640669792819597530430069146585)
def q11EdgeS001G030082P06LogH3 : Rat := ((8795334441797164856741936214151000454897332106255 : Rat) / 61565009927175170080381276589012269459492402444053)
def q11EdgeS001G030082P06LogH4 : Rat := ((3278765393739288973748948 : Rat) / 29507713235671453206562611)
def q11EdgeS001G030082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P06LogP1 : Rat := ((14509975088241446641 : Rat) / 298057709451226800066289)
def q11EdgeS001G030082P06LogP2 : Rat := ((210539377061387377236040855296450182881 : Rat) / 88838398163311933737923920041864746694794231521)
def q11EdgeS001G030082P06LogP3 : Rat := ((3054921116254603515802315539135146937086449024408453152721 : Rat) / 26478969467872828948531539862200624347215425293122595330331177613295569)
def q11EdgeS001G030082P06LogP4 : Rat := ((44326829293397049321648457325243530629290163919549520626157917440178345460161 : Rat) / 7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441)
def q11EdgeS001G030082P06LogP5 : Rat := ((643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201 : Rat) / 2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449)
def q11EdgeS001G030082P06LogP6 : Rat := ((9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841 : Rat) / 701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761)
theorem q11EdgeS001G030082P06LogH6_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 6 0 = q11EdgeS001G030082P06LogH6 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P06LogH5_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 5 1 = q11EdgeS001G030082P06LogH5 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14509975088241446641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298057709451226800066289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH6)) = q11EdgeS001G030082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 5 0 q11EdgeS001G030082P06LogH6 q11EdgeS001G030082P06LogH5 q11EdgeS001G030082P06LogH6_exact hBridge32
theorem q11EdgeS001G030082P06LogH4_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 4 2 = q11EdgeS001G030082P06LogH4 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH4 = N3.frac (3278765393739288973748948) (29507713235671453206562611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3278634803963494800729179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14509975088241446641 : Int) * (1 : Int) * (3278634803963494800729179 : Int) = (14509975088241446641 : Int) * 298057709451226800066289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH5) = N3.frac (14509975088241446641) (3278634803963494800729179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3278634803963494800729179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29507713235671453206562611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3278634803963494800729179 + (14509975088241446641 : Int) * 9) * (29507713235671453206562611 : Int) = (3278765393739288973748948 : Int) * 9 * 3278634803963494800729179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH5)) = N3.frac (3278765393739288973748948) (29507713235671453206562611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29507713235671453206562611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29507713235671453206562611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3278765393739288973748948 : Int) * 29507713235671453206562611 = (3278765393739288973748948 : Int) * 29507713235671453206562611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH5)) = q11EdgeS001G030082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 4 1 q11EdgeS001G030082P06LogH5 q11EdgeS001G030082P06LogH4 q11EdgeS001G030082P06LogH5_exact hBridge32
theorem q11EdgeS001G030082P06LogH3_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 3 3 = q11EdgeS001G030082P06LogH3 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH3 = N3.frac (8795334441797164856741936214151000454897332106255) (61565009927175170080381276589012269459492402444053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P06LogH4 = N3.frac (3278765393739288973748948) (29507713235671453206562611) := rfl
  have hInt19 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29507713235671453206562611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8795001418167881440054468084144609922784628920579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14509975088241446641 : Int) * (3278765393739288973748948 : Int) * (8795001418167881440054468084144609922784628920579 : Int) = (47574804183345241066875715198647444671883668 : Int) * 298057709451226800066289 * 29507713235671453206562611 := rfl
  have hBridge23 : ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH4) = N3.frac (47574804183345241066875715198647444671883668) (8795001418167881440054468084144609922784628920579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8795001418167881440054468084144609922784628920579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61565009927175170080381276589012269459492402444053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8795001418167881440054468084144609922784628920579 + (47574804183345241066875715198647444671883668 : Int) * 7) * (61565009927175170080381276589012269459492402444053 : Int) = (8795334441797164856741936214151000454897332106255 : Int) * 7 * 8795001418167881440054468084144609922784628920579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH4)) = N3.frac (8795334441797164856741936214151000454897332106255) (61565009927175170080381276589012269459492402444053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61565009927175170080381276589012269459492402444053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61565009927175170080381276589012269459492402444053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8795334441797164856741936214151000454897332106255 : Int) * 61565009927175170080381276589012269459492402444053 = (8795334441797164856741936214151000454897332106255 : Int) * 61565009927175170080381276589012269459492402444053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH4)) = q11EdgeS001G030082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 3 2 q11EdgeS001G030082P06LogH4 q11EdgeS001G030082P06LogH3 q11EdgeS001G030082P06LogH4_exact hBridge32
theorem q11EdgeS001G030082P06LogH2_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 2 4 = q11EdgeS001G030082P06LogH2 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH2 = N3.frac (18350563941654086605592246115098883670802157627994888799178567869638026592) (91749629206179352306661785622525163363101448640669792819597530430069146585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P06LogH3 = N3.frac (8795334441797164856741936214151000454897332106255) (61565009927175170080381276589012269459492402444053) := rfl
  have hInt19 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61565009927175170080381276589012269459492402444053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18349925841235870461332357124505032672620289728133958563919506086013829317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14509975088241446641 : Int) * (8795334441797164856741936214151000454897332106255 : Int) * (18349925841235870461332357124505032672620289728133958563919506086013829317 : Int) = (127620083643228851977798118770199636373579972186047051812356724839455 : Int) * 298057709451226800066289 * 61565009927175170080381276589012269459492402444053 := rfl
  have hBridge23 : ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH3) = N3.frac (127620083643228851977798118770199636373579972186047051812356724839455) (18349925841235870461332357124505032672620289728133958563919506086013829317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18349925841235870461332357124505032672620289728133958563919506086013829317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91749629206179352306661785622525163363101448640669792819597530430069146585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18349925841235870461332357124505032672620289728133958563919506086013829317 + (127620083643228851977798118770199636373579972186047051812356724839455 : Int) * 5) * (91749629206179352306661785622525163363101448640669792819597530430069146585 : Int) = (18350563941654086605592246115098883670802157627994888799178567869638026592 : Int) * 5 * 18349925841235870461332357124505032672620289728133958563919506086013829317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH3)) = N3.frac (18350563941654086605592246115098883670802157627994888799178567869638026592) (91749629206179352306661785622525163363101448640669792819597530430069146585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91749629206179352306661785622525163363101448640669792819597530430069146585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91749629206179352306661785622525163363101448640669792819597530430069146585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18350563941654086605592246115098883670802157627994888799178567869638026592 : Int) * 91749629206179352306661785622525163363101448640669792819597530430069146585 = (18350563941654086605592246115098883670802157627994888799178567869638026592 : Int) * 91749629206179352306661785622525163363101448640669792819597530430069146585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH3)) = q11EdgeS001G030082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 2 3 q11EdgeS001G030082P06LogH3 q11EdgeS001G030082P06LogH2 q11EdgeS001G030082P06LogH3_exact hBridge32
theorem q11EdgeS001G030082P06LogH1_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 1 5 = q11EdgeS001G030082P06LogH1 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH1 = N3.frac (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827) (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P06LogH2 = N3.frac (18350563941654086605592246115098883670802157627994888799178567869638026592) (91749629206179352306661785622525163363101448640669792819597530430069146585) := rfl
  have hInt19 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91749629206179352306661785622525163363101448640669792819597530430069146585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14509975088241446641 : Int) * (18350563941654086605592246115098883670802157627994888799178567869638026592 : Int) * (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) = (266266225648582564184706071810892922360085225004019938602243148117695186198716167502507077472 : Int) * 298057709451226800066289 * 91749629206179352306661785622525163363101448640669792819597530430069146585 := rfl
  have hBridge23 : ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH2) = N3.frac (266266225648582564184706071810892922360085225004019938602243148117695186198716167502507077472) (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 + (266266225648582564184706071810892922360085225004019938602243148117695186198716167502507077472 : Int) * 3) * (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) = (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827 : Int) * 3 * 27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH2)) = N3.frac (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827) (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827 : Int) * 27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 = (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827 : Int) * 27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH2)) = q11EdgeS001G030082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 1 4 q11EdgeS001G030082P06LogH2 q11EdgeS001G030082P06LogH1 q11EdgeS001G030082P06LogH2_exact hBridge32
theorem q11EdgeS001G030082P06LogH0_exact : hsum (q11EdgeS001G030082P06LogY ^ 2) 0 6 = q11EdgeS001G030082P06LogH0 := by
  have hBridge1 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt2 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge6 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge8 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P06LogH0 = N3.frac (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892) (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P06LogH1 = N3.frac (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827) (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065) := rfl
  have hInt19 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14509975088241446641 : Int) * (9115827707623381244430957305523486986472724554345096677600036450359959489449965133487279726401827 : Int) * (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) = (132270432946316395522960024733667655570444482954524306728692942070241749567025168368992792414025585953852896145413107 : Int) * 298057709451226800066289 * 27346684324193197985600317798355028280651093407360277972984302621635525382791299251959331657973065 := rfl
  have hBridge23 : ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH1) = N3.frac (132270432946316395522960024733667655570444482954524306728692942070241749567025168368992792414025585953852896145413107) (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 + (132270432946316395522960024733667655570444482954524306728692942070241749567025168368992792414025585953852896145413107 : Int) * 1) * (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) = (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892 : Int) * 1 * 8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH1)) = N3.frac (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892) (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892 : Int) * 8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 = (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892 : Int) * 8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P06LogY ^ 2) * q11EdgeS001G030082P06LogH1)) = q11EdgeS001G030082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 0 5 q11EdgeS001G030082P06LogH1 q11EdgeS001G030082P06LogH0 q11EdgeS001G030082P06LogH1_exact hBridge32
theorem q11EdgeS001G030082P06LogP0_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P06LogP0 := by
  have hBridge1 : q11EdgeS001G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P06LogP1_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P06LogP1 := by
  have hBridge1 : q11EdgeS001G030082P06LogP1 = N3.frac (14509975088241446641) (298057709451226800066289) := rfl
  have hBridge2 : q11EdgeS001G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt4 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge8 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge10 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14509975088241446641 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 1 * 298057709451226800066289 := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogP0 * (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14509975088241446641 : Int) * 298057709451226800066289 = (14509975088241446641 : Int) * 298057709451226800066289 := rfl
  have hBridge19 : (q11EdgeS001G030082P06LogP0 * (q11EdgeS001G030082P06LogY ^ 2)) = q11EdgeS001G030082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 0 q11EdgeS001G030082P06LogP0 q11EdgeS001G030082P06LogP1 q11EdgeS001G030082P06LogP0_exact hBridge19
theorem q11EdgeS001G030082P06LogP2_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P06LogP2 := by
  have hBridge1 : q11EdgeS001G030082P06LogP2 = N3.frac (210539377061387377236040855296450182881) (88838398163311933737923920041864746694794231521) := rfl
  have hBridge2 : q11EdgeS001G030082P06LogP1 = N3.frac (14509975088241446641) (298057709451226800066289) := rfl
  have hBridge3 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt4 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge8 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge10 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge9.trans hBridge8
  have hInt11 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88838398163311933737923920041864746694794231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14509975088241446641 : Int) * (14509975088241446641 : Int) * (88838398163311933737923920041864746694794231521 : Int) = (210539377061387377236040855296450182881 : Int) * 298057709451226800066289 * 298057709451226800066289 := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogP1 * (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (210539377061387377236040855296450182881) (88838398163311933737923920041864746694794231521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88838398163311933737923920041864746694794231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88838398163311933737923920041864746694794231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210539377061387377236040855296450182881 : Int) * 88838398163311933737923920041864746694794231521 = (210539377061387377236040855296450182881 : Int) * 88838398163311933737923920041864746694794231521 := rfl
  have hBridge19 : (q11EdgeS001G030082P06LogP1 * (q11EdgeS001G030082P06LogY ^ 2)) = q11EdgeS001G030082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 1 q11EdgeS001G030082P06LogP1 q11EdgeS001G030082P06LogP2 q11EdgeS001G030082P06LogP1_exact hBridge19
theorem q11EdgeS001G030082P06LogP3_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P06LogP3 := by
  have hBridge1 : q11EdgeS001G030082P06LogP3 = N3.frac (3054921116254603515802315539135146937086449024408453152721) (26478969467872828948531539862200624347215425293122595330331177613295569) := rfl
  have hBridge2 : q11EdgeS001G030082P06LogP2 = N3.frac (210539377061387377236040855296450182881) (88838398163311933737923920041864746694794231521) := rfl
  have hBridge3 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt4 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge8 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge10 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge9.trans hBridge8
  have hInt11 : (88838398163311933737923920041864746694794231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26478969467872828948531539862200624347215425293122595330331177613295569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210539377061387377236040855296450182881 : Int) * (14509975088241446641 : Int) * (26478969467872828948531539862200624347215425293122595330331177613295569 : Int) = (3054921116254603515802315539135146937086449024408453152721 : Int) * 88838398163311933737923920041864746694794231521 * 298057709451226800066289 := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogP2 * (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (3054921116254603515802315539135146937086449024408453152721) (26478969467872828948531539862200624347215425293122595330331177613295569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26478969467872828948531539862200624347215425293122595330331177613295569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26478969467872828948531539862200624347215425293122595330331177613295569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3054921116254603515802315539135146937086449024408453152721 : Int) * 26478969467872828948531539862200624347215425293122595330331177613295569 = (3054921116254603515802315539135146937086449024408453152721 : Int) * 26478969467872828948531539862200624347215425293122595330331177613295569 := rfl
  have hBridge19 : (q11EdgeS001G030082P06LogP2 * (q11EdgeS001G030082P06LogY ^ 2)) = q11EdgeS001G030082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 2 q11EdgeS001G030082P06LogP2 q11EdgeS001G030082P06LogP3 q11EdgeS001G030082P06LogP2_exact hBridge19
theorem q11EdgeS001G030082P06LogP4_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P06LogP4 := by
  have hBridge1 : q11EdgeS001G030082P06LogP4 = N3.frac (44326829293397049321648457325243530629290163919549520626157917440178345460161) (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441) := rfl
  have hBridge2 : q11EdgeS001G030082P06LogP3 = N3.frac (3054921116254603515802315539135146937086449024408453152721) (26478969467872828948531539862200624347215425293122595330331177613295569) := rfl
  have hBridge3 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt4 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge8 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge10 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge9.trans hBridge8
  have hInt11 : (26478969467872828948531539862200624347215425293122595330331177613295569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3054921116254603515802315539135146937086449024408453152721 : Int) * (14509975088241446641 : Int) * (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 : Int) = (44326829293397049321648457325243530629290163919549520626157917440178345460161 : Int) * 26478969467872828948531539862200624347215425293122595330331177613295569 * 298057709451226800066289 := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogP3 * (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (44326829293397049321648457325243530629290163919549520626157917440178345460161) (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44326829293397049321648457325243530629290163919549520626157917440178345460161 : Int) * 7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 = (44326829293397049321648457325243530629290163919549520626157917440178345460161 : Int) * 7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 := rfl
  have hBridge19 : (q11EdgeS001G030082P06LogP3 * (q11EdgeS001G030082P06LogY ^ 2)) = q11EdgeS001G030082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 3 q11EdgeS001G030082P06LogP3 q11EdgeS001G030082P06LogP4 q11EdgeS001G030082P06LogP3_exact hBridge19
theorem q11EdgeS001G030082P06LogP5_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P06LogP5 := by
  have hBridge1 : q11EdgeS001G030082P06LogP5 = N3.frac (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201) (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449) := rfl
  have hBridge2 : q11EdgeS001G030082P06LogP4 = N3.frac (44326829293397049321648457325243530629290163919549520626157917440178345460161) (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441) := rfl
  have hBridge3 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt4 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge8 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge10 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge9.trans hBridge8
  have hInt11 : (7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44326829293397049321648457325243530629290163919549520626157917440178345460161 : Int) * (14509975088241446641 : Int) * (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 : Int) = (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201 : Int) * 7892260988223145161789413506018767180563086120450296673299943036547049172522741486856949973441 * 298057709451226800066289 := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogP4 * (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201) (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201 : Int) * 2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 = (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201 : Int) * 2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 := rfl
  have hBridge19 : (q11EdgeS001G030082P06LogP4 * (q11EdgeS001G030082P06LogY ^ 2)) = q11EdgeS001G030082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 4 q11EdgeS001G030082P06LogP4 q11EdgeS001G030082P06LogP5 q11EdgeS001G030082P06LogP4_exact hBridge19
theorem q11EdgeS001G030082P06LogP6_exact : (q11EdgeS001G030082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P06LogP6 := by
  have hBridge1 : q11EdgeS001G030082P06LogP6 = N3.frac (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841) (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761) := rfl
  have hBridge2 : q11EdgeS001G030082P06LogP5 = N3.frac (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201) (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449) := rfl
  have hBridge3 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hInt4 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge8 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge10 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge9.trans hBridge8
  have hInt11 : (2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643181188787922392588897535920938091568177136573522706760608169199294568805480386421461472769201 : Int) * (14509975088241446641 : Int) * (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 : Int) = (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841 : Int) * 2352349232541066298701324495995654856670510265762095080701650834086025199812262049481588030750498911367127775589430449 * 298057709451226800066289 := rfl
  have hBridge15 : (q11EdgeS001G030082P06LogP5 * (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841) (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841 : Int) * 701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 = (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841 : Int) * 701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 := rfl
  have hBridge19 : (q11EdgeS001G030082P06LogP5 * (q11EdgeS001G030082P06LogY ^ 2)) = q11EdgeS001G030082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06LogY ^ 2) 5 q11EdgeS001G030082P06LogP5 q11EdgeS001G030082P06LogP6 q11EdgeS001G030082P06LogP5_exact hBridge19
def q11EdgeS001G030082P06LogPositive : QI := ⟨((186695010185 : Rat) / 274877906944), ((373390020371 : Rat) / 549755813888)⟩
theorem q11EdgeS001G030082P06LogPositive_exact : logPos q11EdgeS001G030082P06LogArgument q11EdgeS001G030082P06LogK = q11EdgeS001G030082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P06LogArgument q11EdgeS001G030082P06LogK q11EdgeS001G030082P06LogDown q11EdgeS001G030082P06LogUp q11EdgeS001G030082P06LogY q11EdgeS001G030082P06LogH0 q11EdgeS001G030082P06LogP6 q11EdgeS001G030082P06LogPositive
    q11EdgeS001G030082P06LogDown_exact q11EdgeS001G030082P06LogUp_exact q11EdgeS001G030082P06LogY_exact q11EdgeS001G030082P06LogH0_exact q11EdgeS001G030082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06LogDown = N3.frac (271068710823) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G030082P06LogUp = N3.frac (1084274843293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P06LogY = N3.frac (-3809196121) (545946617767) := rfl
  have hBridge7 : q11EdgeS001G030082P06LogH0 = N3.frac (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892) (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785) := rfl
  have hBridge8 : q11EdgeS001G030082P06LogP6 = N3.frac (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841) (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271068710823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271068710822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (545946617767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545946617766 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3809196121 : Int) * 1 < (0 : Int) * 545946617767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3809196120 rfl
  have hBridge16 : q11EdgeS001G030082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082P06LogY) = N3.frac (3809196121) (545946617767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3809196121) (545946617767))
  have hInt18 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3809196121 : Int) * (8151022361187741041395612338649677746018888515348613978937948833050147559099055026622071519342892753473051595313521918892 : Int) * (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) = (-31048842760420604127636666946804090848035173325397389331296810394551098680597738662174346564465523545448557414901129472291883017932 : Int) * 545946617767 * 8150890090754794725000089378624944078363318070865659454631220140108077317349488001453702526550478727887097742417376505785 := rfl
  have hBridge22 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0) = N3.frac (-31048842760420604127636666946804090848035173325397389331296810394551098680597738662174346564465523545448557414901129472291883017932) (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31048842760420604127636666946804090848035173325397389331296810394551098680597738662174346564465523545448557414901129472291883017932 : Int) * (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) = (-62097685520841208255273333893608181696070346650794778662593620789102197361195477324348693128931047090897114829802258944583766035864 : Int) * 1 * 4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) = N3.frac (-62097685520841208255273333893608181696070346650794778662593620789102197361195477324348693128931047090897114829802258944583766035864) (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382782731752049937013888764730642358492760556599297884374254029656216353886526790610731984394332550050345912223667830134266264988623318701566631247431687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3809196121 : Int) * (9332543026538272769329489794656669450185800449031074947617429021895629934111551658055646060125740766575724549703841 : Int) * (382782731752049937013888764730642358492760556599297884374254029656216353886526790610731984394332550050345912223667830134266264988623318701566631247431687 : Int) = (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * 545946617767 * 701135824080541486245922547368802112498279912068980165174915339693470961358909864347502895946688921161014373852544277949733689440880955033761 := rfl
  have hBridge32 : ((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) = N3.frac (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761) (382782731752049937013888764730642358492760556599297884374254029656216353886526790610731984394332550050345912223667830134266264988623318701566631247431687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (545946617767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3809196121 : Int) * (-3809196121 : Int) * (298057709451226800066289 : Int) = (14509975088241446641 : Int) * 545946617767 * 545946617767 := rfl
  have hBridge37 : (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) = N3.frac (14509975088241446641) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082P06LogY ^ 2) = (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogY) := pow_two q11EdgeS001G030082P06LogY
  have hBridge39 : (q11EdgeS001G030082P06LogY ^ 2) = N3.frac (14509975088241446641) (298057709451226800066289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298057709451226800066289 - (14509975088241446641 : Int) * 1) * (298057709451226800066289 : Int) = (298043199476138558619648 : Int) * 1 * 298057709451226800066289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2)) = N3.frac (298043199476138558619648) (298057709451226800066289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (382782731752049937013888764730642358492760556599297884374254029656216353886526790610731984394332550050345912223667830134266264988623318701566631247431687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298057709451226800066289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (382764097213415934262611879843873578796946256592497658993754001554532710931192856544884217729863731204261713555192673710540789240144056038072777057501184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298043199476138558619648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * 298057709451226800066289 * (382764097213415934262611879843873578796946256592497658993754001554532710931192856544884217729863731204261713555192673710540789240144056038072777057501184 : Int) = (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * 382782731752049937013888764730642358492760556599297884374254029656216353886526790610731984394332550050345912223667830134266264988623318701566631247431687 * (298043199476138558619648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))) = N3.frac (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761) (382764097213415934262611879843873578796946256592497658993754001554532710931192856544884217729863731204261713555192673710540789240144056038072777057501184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (382764097213415934262611879843873578796946256592497658993754001554532710931192856544884217729863731204261713555192673710540789240144056038072777057501184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * (191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 : Int) = (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * 1 * 382764097213415934262611879843873578796946256592497658993754001554532710931192856544884217729863731204261713555192673710540789240144056038072777057501184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2)))) = N3.frac (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761) (191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G030082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G030082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G030082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1084274843293 : Int) * 274877906944 - (271068710823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G030082P06LogUp - q11EdgeS001G030082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084274843292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271068710823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1084274843292 : Int) = (1 : Int) * 1099511627776 * (271068710823 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082P06LogUp - q11EdgeS001G030082P06LogDown) / q11EdgeS001G030082P06LogDown) = N3.frac (1) (1084274843292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62097685520841208255273333893608181696070346650794778662593620789102197361195477324348693128931047090897114829802258944583766035864 : Int) * 191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 - (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * 4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095) * (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 : Int) = (-1028210715149699853163132876814766946431791406863228781878296197445771734601353838696936874958490896906443792004786004829195886049598300772486586343796089 : Int) * 4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 * 191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) = N3.frac (-1028210715149699853163132876814766946431791406863228781878296197445771734601353838696936874958490896906443792004786004829195886049598300772486586343796089) (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1028210715149699853163132876814766946431791406863228781878296197445771734601353838696936874958490896906443792004786004829195886049598300772486586343796089 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920) * (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 : Int) = (4772598393863470493582220177279652820076153107631105779657209644173934546850089414864191918965542638919917397494761726656023923916949644033158000522540529821582342202839 : Int) * 73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogK : Rat) * L2.lo)) = N3.frac (4772598393863470493582220177279652820076153107631105779657209644173934546850089414864191918965542638919917397494761726656023923916949644033158000522540529821582342202839) (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24560696237860855781850928956648554639470718131351933118765881766415848951418208294963403970999589418940126619791529896426367309575910262443003194522992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62097685520841208255273333893608181696070346650794778662593620789102197361195477324348693128931047090897114829802258944583766035864 : Int) * 191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 + (35549486695755188690969820296715271796426953799729228898924588822197657611869208157156685374379904500291816407496342836000761 : Int) * 4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095) * (24560696237860855781850928956648554639470718131351933118765881766415848951418208294963403970999589418940126619791529896426367309575910262443003194522992640 : Int) = (-342736905049899951054377616480554063566765371605489051135845638065672436269949195508334493955431511922384503664712755518889806941633222333434200874403373 : Int) * 4449950876838135856252171675032988884801968505788738001083940419776416673244283683482797273609576379084641754710508073782729459282095 * 191382048606707967131305939921936789398473128296248829496877000777266355465596428272442108864931865602130856777596336855270394620072028019036388528750592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) = N3.frac (-342736905049899951054377616480554063566765371605489051135845638065672436269949195508334493955431511922384503664712755518889806941633222333434200874403373) (24560696237860855781850928956648554639470718131351933118765881766415848951418208294963403970999589418940126619791529896426367309575910262443003194522992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24560696237860855781850928956648554639470718131351933118765881766415848951418208294963403970999589418940126619791529896426367309575910262443003194522992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084274843292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-342736905049899951054377616480554063566765371605489051135845638065672436269949195508334493955431511922384503664712755518889806941633222333434200874403373 : Int) * 1084274843292 + (1 : Int) * 24560696237860855781850928956648554639470718131351933118765881766415848951418208294963403970999589418940126619791529896426367309575910262443003194522992640) * (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 : Int) = (-1028210715081744676328194832061366957017649974438312607029636055886731311818728577658680578259165541389371841943177787437175425715776900645698650042356359 : Int) * 24560696237860855781850928956648554639470718131351933118765881766415848951418208294963403970999589418940126619791529896426367309575910262443003194522992640 * 1084274843292 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogUp - q11EdgeS001G030082P06LogDown) / q11EdgeS001G030082P06LogDown)) = N3.frac (-1028210715081744676328194832061366957017649974438312607029636055886731311818728577658680578259165541389371841943177787437175425715776900645698650042356359) (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1028210715081744676328194832061366957017649974438312607029636055886731311818728577658680578259165541389371841943177787437175425715776900645698650042356359 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920) * (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 : Int) = (4772598393869951204270679586370360842838422530094986493956132401890408719646236084856400766350336872280395051186492892126990343155344952510184657458248333622864176765481 : Int) * 73682088713582567345552786869945663918412154394055799356297645299247546854254624884890211912998768256820379859374589689279101928727730787329009583568977920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogUp - q11EdgeS001G030082P06LogDown) / q11EdgeS001G030082P06LogDown)) + ((q11EdgeS001G030082P06LogK : Rat) * L2.hi)) = N3.frac (4772598393869951204270679586370360842838422530094986493956132401890408719646236084856400766350336872280395051186492892126990343155344952510184657458248333622864176765481) (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746780040740 : Int) * 7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 ≤ (4772598393863470493582220177279652820076153107631105779657209644173934546850089414864191918965542638919917397494761726656023923916949644033158000522540529821582342202839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3381053669327999771257096872866998793600053817271881209947768593234049902380145470331679065458769491610665273020701148478629809090718457917607612981471931462170458456064 rfl
  have hInt115 : (4772598393863470493582220177279652820076153107631105779657209644173934546850089414864191918965542638919917397494761726656023923916949644033158000522540529821582342202839 : Int) * 1099511627776 < ((746780040740 : Int)+1) * 7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645817889203052565011593891555004372447247894197368454005787972932593893992709228315840228612310549971478497137550584278852903533614998820769918410528068537829541543935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogK : Rat) * L2.lo))) = N3.frac (746780040740) 1099511627776 := root129_rdn_cert (746780040740 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746780040742 : Int)-1) * 7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 < (4772598393869951204270679586370360842838422530094986493956132401890408719646236084856400766350336872280395051186492892126990343155344952510184657458248333622864176765481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3479798869010273942015876252130308196685656850504791526125594449621728649582733797488027924384477045497070961234342700363214918203616069102837617842902286772212917600255 rfl
  have hInt119 : (4772598393869951204270679586370360842838422530094986493956132401890408719646236084856400766350336872280395051186492892126990343155344952510184657458248333622864176765481 : Int) * 1099511627776 ≤ (746780040742 : Int) * 7026871558531052336268690764422003166047301711469249663953556566166643796372854698647519294071080041582143770158251732757482712624333456738377531392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3547072689520778394252814512291694969361644860964458137827962116544915146790120901159491369686602996085072808923909032394267794420717387635539913549097713227787082399744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogUp - q11EdgeS001G030082P06LogDown) / q11EdgeS001G030082P06LogDown)) + ((q11EdgeS001G030082P06LogK : Rat) * L2.hi))) = N3.frac (746780040742) 1099511627776 := root129_rup_cert (746780040742 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082P06LogPositive.lo = N3.frac (186695010185) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G030082P06LogPositive.hi = N3.frac (373390020371) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746780040740 : Int) * 274877906944 = (186695010185 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogK : Rat) * L2.lo))) = q11EdgeS001G030082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746780040742 : Int) * 549755813888 = (373390020371 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082P06LogY * q11EdgeS001G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P06LogY) * q11EdgeS001G030082P06LogP6) / ((1 : Rat) - (q11EdgeS001G030082P06LogY ^ 2))))) + ((q11EdgeS001G030082P06LogUp - q11EdgeS001G030082P06LogDown) / q11EdgeS001G030082P06LogDown)) + ((q11EdgeS001G030082P06LogK : Rat) * L2.hi))) = q11EdgeS001G030082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082P06LogValue : QI := ⟨((186695010185 : Rat) / 274877906944), ((373390020371 : Rat) / 549755813888)⟩
theorem q11EdgeS001G030082P06LogValue_exact : logI q11EdgeS001G030082P06LogArgument = q11EdgeS001G030082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P06LogArgument q11EdgeS001G030082P06LogK q11EdgeS001G030082P06LogPositive q11EdgeS001G030082P06LogValue q11EdgeS001G030082P06LogK_exact q11EdgeS001G030082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06LogArgument = N3.frac (79354292140220009210324466749572938642721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (79354292140220009210324466749572938642721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79354292140220009210324466749572938642720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P06LogPositive.lo = N3.frac (186695010185) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G030082P06LogPositive.hi = N3.frac (373390020371) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G030082P06LogValue.lo = N3.frac (186695010185) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G030082P06LogValue.hi = N3.frac (373390020371) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186695010185 : Int) * 274877906944 = (186695010185 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G030082P06LogPositive.lo = q11EdgeS001G030082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373390020371 : Int) * 549755813888 = (373390020371 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G030082P06LogPositive.hi = q11EdgeS001G030082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P06AtanMagnitude : Rat := ((280606079657975724561 : Rat) / 24789517930000000000)
def q11EdgeS001G030082P06AtanReduced : Rat := ((24789517930000000000 : Rat) / 280606079657975724561)
def q11EdgeS001G030082P06AtanRatio : Rat := ((24789517930000000000 : Rat) / 280606079657975724561)
def q11EdgeS001G030082P06AtanDown : Rat := ((12141737647 : Rat) / 137438953472)
def q11EdgeS001G030082P06AtanUp : Rat := ((97133901177 : Rat) / 1099511627776)
def q11EdgeS001G030082P06AtanIndex : Nat := 0
theorem q11EdgeS001G030082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P06AtanArgument = q11EdgeS001G030082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P06AtanArgument = N3.frac (280606079657975724561) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (280606079657975724561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280606079657975724561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P06AtanMagnitude = N3.frac (280606079657975724561) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (280606079657975724561 : Int) * 24789517930000000000 = (280606079657975724561 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P06AtanArgument = q11EdgeS001G030082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P06AtanMagnitude = q11EdgeS001G030082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P06AtanMagnitude = N3.frac (280606079657975724561) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (280606079657975724561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255816561727975724560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (280606079657975724561 : Int) = (24789517930000000000 : Int) * 1 * (280606079657975724561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P06AtanMagnitude) = N3.frac (24789517930000000000) (280606079657975724561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P06AtanReduced = N3.frac (24789517930000000000) (280606079657975724561) := rfl
  have hInt14 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 280606079657975724561 = (24789517930000000000 : Int) * 280606079657975724561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P06AtanMagnitude) = q11EdgeS001G030082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P06AtanIndex_exact : atIdx q11EdgeS001G030082P06AtanReduced = q11EdgeS001G030082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P06AtanReduced = N3.frac (24789517930000000000) (280606079657975724561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (280606079657975724561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280606079657975724560 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 280606079657975724561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82289936217975724560 rfl
  have hBridge13 : q11EdgeS001G030082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P06AtanIndex]
theorem q11EdgeS001G030082P06AtanRatio_exact : (q11EdgeS001G030082P06AtanReduced - (q11EdgeS001G030082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P06AtanReduced * ((q11EdgeS001G030082P06AtanIndex : Rat) / 4)) = q11EdgeS001G030082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P06AtanReduced = N3.frac (24789517930000000000) (280606079657975724561) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 280606079657975724561) * (280606079657975724561 : Int) = (24789517930000000000 : Int) * 280606079657975724561 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P06AtanReduced - ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (280606079657975724561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 280606079657975724561 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P06AtanReduced * ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P06AtanReduced * ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (280606079657975724561 : Int) = (24789517930000000000 : Int) * 280606079657975724561 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P06AtanReduced - ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P06AtanReduced * ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (280606079657975724561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P06AtanRatio = N3.frac (24789517930000000000) (280606079657975724561) := rfl
  have hInt35 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (280606079657975724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 280606079657975724561 = (24789517930000000000 : Int) * 280606079657975724561 := rfl
  have hBridge38 : ((q11EdgeS001G030082P06AtanReduced - ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P06AtanReduced * ((q11EdgeS001G030082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P06AtanDown_exact : rdn q11EdgeS001G030082P06AtanRatio = q11EdgeS001G030082P06AtanDown := by
  have hBridge1 : q11EdgeS001G030082P06AtanRatio = N3.frac (24789517930000000000) (280606079657975724561) := rfl
  have hInt2 : 0 < (280606079657975724561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97133901176 : Int) * 280606079657975724561 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114040113964830016264 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((97133901176 : Int)+1) * 280606079657975724561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166565965693145708296 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P06AtanRatio) = N3.frac (97133901176) 1099511627776 := root129_rdn_cert (97133901176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97133901176 : Int) * 137438953472 = (12141737647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P06AtanRatio) = q11EdgeS001G030082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P06AtanUp_exact : rup q11EdgeS001G030082P06AtanRatio = q11EdgeS001G030082P06AtanUp := by
  have hBridge1 : q11EdgeS001G030082P06AtanRatio = N3.frac (24789517930000000000) (280606079657975724561) := rfl
  have hInt2 : 0 < (280606079657975724561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97133901177 : Int)-1) * 280606079657975724561 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114040113964830016263 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (97133901177 : Int) * 280606079657975724561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166565965693145708297 rfl
  have hBridge5 : (rup q11EdgeS001G030082P06AtanRatio) = N3.frac (97133901177) 1099511627776 := root129_rup_cert (97133901177 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P06AtanUp = N3.frac (97133901177) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97133901177 : Int) * 1099511627776 = (97133901177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P06AtanRatio) = q11EdgeS001G030082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P06AtanH0 : Rat := ((8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G030082P06AtanH1 : Rat := ((146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G030082P06AtanH2 : Rat := ((4644929886733411637995887505516572266237868651742841000019317462626597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G030082P06AtanH3 : Rat := ((35111326226898366042559797373646686120066094335 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G030082P06AtanH4 : Rat := ((206457329108467195533143 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G030082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P06AtanP1 : Rat := ((147421793088577096609 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G030082P06AtanP2 : Rat := ((21733185077451237809511901917680119298881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G030082P06AtanP3 : Rat := ((3203945113643767782174312474484310862792624205928627682594529 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G030082P06AtanP4 : Rat := ((472331333610749165584928086383159601892816298361569940818692321970464383007852161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G030082P06AtanP5 : Rat := ((69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G030082P06AtanP6 : Rat := ((10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G030082P06AtanH6_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 6 0 = q11EdgeS001G030082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P06AtanH5_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 5 1 = q11EdgeS001G030082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-147421793088577096609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH6)) = q11EdgeS001G030082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P06AtanDown ^ 2) 5 0 q11EdgeS001G030082P06AtanH6 q11EdgeS001G030082P06AtanH5 q11EdgeS001G030082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ccbe504b8dcb9d8 : q11EdgeS001G030082P06AtanH4 = N3.frac (206457329108467195533143) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanH4_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 4 2 = q11EdgeS001G030082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH4 = N3.frac (206457329108467195533143) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1ccbe504b8dcb9d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-147421793088577096609 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-147421793088577096609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH5) = N3.frac (-147421793088577096609) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-147421793088577096609 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206457329108467195533143 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH5)) = N3.frac (206457329108467195533143) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206457329108467195533143 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206457329108467195533143 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH5)) = q11EdgeS001G030082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P06AtanDown ^ 2) 4 1 q11EdgeS001G030082P06AtanH5 q11EdgeS001G030082P06AtanH4 q11EdgeS001G030082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4bb0bc1ec024221 : q11EdgeS001G030082P06AtanH3 = N3.frac (35111326226898366042559797373646686120066094335) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanH3_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 3 3 = q11EdgeS001G030082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH3 = N3.frac (35111326226898366042559797373646686120066094335) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f4bb0bc1ec024221
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P06AtanH4 = N3.frac (206457329108467195533143) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1ccbe504b8dcb9d8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-147421793088577096609 : Int) * (206457329108467195533143 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-30436309653448716233254338604045500772412087 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH4) = N3.frac (-30436309653448716233254338604045500772412087) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-30436309653448716233254338604045500772412087 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35111326226898366042559797373646686120066094335 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH4)) = N3.frac (35111326226898366042559797373646686120066094335) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35111326226898366042559797373646686120066094335 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35111326226898366042559797373646686120066094335 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH4)) = q11EdgeS001G030082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P06AtanDown ^ 2) 3 2 q11EdgeS001G030082P06AtanH4 q11EdgeS001G030082P06AtanH3 q11EdgeS001G030082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2476789bb2eed05c : q11EdgeS001G030082P06AtanH2 = N3.frac (4644929886733411637995887505516572266237868651742841000019317462626597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanH2_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 2 4 = q11EdgeS001G030082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH2 = N3.frac (4644929886733411637995887505516572266237868651742841000019317462626597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2476789bb2eed05c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P06AtanH3 = N3.frac (35111326226898366042559797373646686120066094335) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f4bb0bc1ec024221
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147421793088577096609 : Int) * (35111326226898366042559797373646686120066094335 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5176174670087341286034571661915749593953323892462636466376602610015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH3) = N3.frac (-5176174670087341286034571661915749593953323892462636466376602610015) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5176174670087341286034571661915749593953323892462636466376602610015 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4644929886733411637995887505516572266237868651742841000019317462626597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH3)) = N3.frac (4644929886733411637995887505516572266237868651742841000019317462626597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4644929886733411637995887505516572266237868651742841000019317462626597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4644929886733411637995887505516572266237868651742841000019317462626597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH3)) = q11EdgeS001G030082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P06AtanDown ^ 2) 2 3 q11EdgeS001G030082P06AtanH3 q11EdgeS001G030082P06AtanH2 q11EdgeS001G030082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_10dae3fefdd7dc28 : q11EdgeS001G030082P06AtanH1 = N3.frac (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanH1_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 1 5 = q11EdgeS001G030082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH1 = N3.frac (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_10dae3fefdd7dc28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P06AtanH2 = N3.frac (4644929886733411637995887505516572266237868651742841000019317462626597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2476789bb2eed05c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-147421793088577096609 : Int) * (4644929886733411637995887505516572266237868651742841000019317462626597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-684763892672960859999637492776477137423697403215503955676439018459460672981737829361909573 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH2) = N3.frac (-684763892672960859999637492776477137423697403215503955676439018459460672981737829361909573) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-684763892672960859999637492776477137423697403215503955676439018459460672981737829361909573 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH2)) = N3.frac (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH2)) = q11EdgeS001G030082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P06AtanDown ^ 2) 1 4 q11EdgeS001G030082P06AtanH2 q11EdgeS001G030082P06AtanH1 q11EdgeS001G030082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_acc9202a303deecb : q11EdgeS001G030082P06AtanH0 = N3.frac (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanH0_exact : hsum (-q11EdgeS001G030082P06AtanDown ^ 2) 0 6 = q11EdgeS001G030082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge8 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (-147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P06AtanH0 = N3.frac (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_acc9202a303deecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P06AtanH1 = N3.frac (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_10dae3fefdd7dc28
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-147421793088577096609 : Int) * (146363770648972753492503785639275508863479177264544269137119949669309939403684130648252088507 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-21577209512276814780843498350943896715509826103871982360490159914035399189492149450735640294647036091670557572763 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH1) = N3.frac (-21577209512276814780843498350943896715509826103871982360490159914035399189492149450735640294647036091670557572763) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-21577209512276814780843498350943896715509826103871982360490159914035399189492149450735640294647036091670557572763 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH1)) = N3.frac (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P06AtanDown ^ 2)) * q11EdgeS001G030082P06AtanH1)) = q11EdgeS001G030082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P06AtanDown ^ 2) 0 5 q11EdgeS001G030082P06AtanH1 q11EdgeS001G030082P06AtanH0 q11EdgeS001G030082P06AtanH1_exact hBridge33
theorem q11EdgeS001G030082P06AtanP0_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e4bf5f7ed632713d : q11EdgeS001G030082P06AtanP1 = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanP1_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP1 = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e4bf5f7ed632713d
  have hBridge2 : q11EdgeS001G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge10 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (147421793088577096609 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06AtanP0 * (q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147421793088577096609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (147421793088577096609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P06AtanP0 * (q11EdgeS001G030082P06AtanDown ^ 2)) = q11EdgeS001G030082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06AtanDown ^ 2) 0 q11EdgeS001G030082P06AtanP0 q11EdgeS001G030082P06AtanP1 q11EdgeS001G030082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7c0ffd5ca6cb1a1 : q11EdgeS001G030082P06AtanP2 = N3.frac (21733185077451237809511901917680119298881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanP2_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP2 = N3.frac (21733185077451237809511901917680119298881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e7c0ffd5ca6cb1a1
  have hBridge2 : q11EdgeS001G030082P06AtanP1 = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e4bf5f7ed632713d
  have hBridge3 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge10 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147421793088577096609 : Int) * (147421793088577096609 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (21733185077451237809511901917680119298881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06AtanP1 * (q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (21733185077451237809511901917680119298881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21733185077451237809511901917680119298881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (21733185077451237809511901917680119298881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P06AtanP1 * (q11EdgeS001G030082P06AtanDown ^ 2)) = q11EdgeS001G030082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06AtanDown ^ 2) 1 q11EdgeS001G030082P06AtanP1 q11EdgeS001G030082P06AtanP2 q11EdgeS001G030082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc696117547ce5d1 : q11EdgeS001G030082P06AtanP3 = N3.frac (3203945113643767782174312474484310862792624205928627682594529) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanP3_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP3 = N3.frac (3203945113643767782174312474484310862792624205928627682594529) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cc696117547ce5d1
  have hBridge2 : q11EdgeS001G030082P06AtanP2 = N3.frac (21733185077451237809511901917680119298881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e7c0ffd5ca6cb1a1
  have hBridge3 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge10 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21733185077451237809511901917680119298881 : Int) * (147421793088577096609 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3203945113643767782174312474484310862792624205928627682594529 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06AtanP2 * (q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (3203945113643767782174312474484310862792624205928627682594529) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3203945113643767782174312474484310862792624205928627682594529 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3203945113643767782174312474484310862792624205928627682594529 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P06AtanP2 * (q11EdgeS001G030082P06AtanDown ^ 2)) = q11EdgeS001G030082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06AtanDown ^ 2) 2 q11EdgeS001G030082P06AtanP2 q11EdgeS001G030082P06AtanP3 q11EdgeS001G030082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_342c0cad7b67c443 : q11EdgeS001G030082P06AtanP4 = N3.frac (472331333610749165584928086383159601892816298361569940818692321970464383007852161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanP4_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP4 = N3.frac (472331333610749165584928086383159601892816298361569940818692321970464383007852161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_342c0cad7b67c443
  have hBridge2 : q11EdgeS001G030082P06AtanP3 = N3.frac (3203945113643767782174312474484310862792624205928627682594529) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cc696117547ce5d1
  have hBridge3 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge10 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3203945113643767782174312474484310862792624205928627682594529 : Int) * (147421793088577096609 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (472331333610749165584928086383159601892816298361569940818692321970464383007852161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06AtanP3 * (q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (472331333610749165584928086383159601892816298361569940818692321970464383007852161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472331333610749165584928086383159601892816298361569940818692321970464383007852161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (472331333610749165584928086383159601892816298361569940818692321970464383007852161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P06AtanP3 * (q11EdgeS001G030082P06AtanDown ^ 2)) = q11EdgeS001G030082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06AtanDown ^ 2) 3 q11EdgeS001G030082P06AtanP3 q11EdgeS001G030082P06AtanP4 q11EdgeS001G030082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58391c8a053ed533 : q11EdgeS001G030082P06AtanP5 = N3.frac (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanP5_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP5 = N3.frac (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_58391c8a053ed533
  have hBridge2 : q11EdgeS001G030082P06AtanP4 = N3.frac (472331333610749165584928086383159601892816298361569940818692321970464383007852161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_342c0cad7b67c443
  have hBridge3 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge10 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472331333610749165584928086383159601892816298361569940818692321970464383007852161 : Int) * (147421793088577096609 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06AtanP4 * (q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P06AtanP4 * (q11EdgeS001G030082P06AtanDown ^ 2)) = q11EdgeS001G030082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06AtanDown ^ 2) 4 q11EdgeS001G030082P06AtanP4 q11EdgeS001G030082P06AtanP5 q11EdgeS001G030082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9834f8a930067380 : q11EdgeS001G030082P06AtanP6 = N3.frac (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanP6_exact : (q11EdgeS001G030082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P06AtanP6 = N3.frac (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9834f8a930067380
  have hBridge2 : q11EdgeS001G030082P06AtanP5 = N3.frac (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_58391c8a053ed533
  have hBridge3 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12141737647 : Int) * (12141737647 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (147421793088577096609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P06AtanDown ^ 2) = (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanDown) := pow_two q11EdgeS001G030082P06AtanDown
  have hBridge10 : (q11EdgeS001G030082P06AtanDown ^ 2) = N3.frac (147421793088577096609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69631932132815544232481129911546586618083797971611571493458059081026874741880655551824771870486422049 : Int) * (147421793088577096609 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P06AtanP5 * (q11EdgeS001G030082P06AtanDown ^ 2)) = N3.frac (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P06AtanP5 * (q11EdgeS001G030082P06AtanDown ^ 2)) = q11EdgeS001G030082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P06AtanDown ^ 2) 5 q11EdgeS001G030082P06AtanP5 q11EdgeS001G030082P06AtanP6 q11EdgeS001G030082P06AtanP5_exact hBridge19
def q11EdgeS001G030082P06AtanSeries : QI := ⟨((1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Rat) / (3465 * 2 ^ 481)), ((1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Rat) / (3465 * 2 ^ 481))⟩
def q11EdgeS001G030082P06AtanShifted : QI := ⟨((1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Rat) / (3465 * 2 ^ 481)), ((1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Rat) / (3465 * 2 ^ 481))⟩
def q11EdgeS001G030082P06AtanPositive : QI := ⟨((611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953 : Rat) / (66089630126953125 * 2 ^ 481)), ((611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071 : Rat) / (66089630126953125 * 2 ^ 481))⟩
def q11EdgeS001G030082P06AtanValue : QI := ⟨((407556610085 : Rat) / 274877906944), ((815113220171 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d0f4cf38bef49c0d : q11EdgeS001G030082P06AtanSeries.lo = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a6566f40db3fcfc : q11EdgeS001G030082P06AtanSeries.hi = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanSeries_exact : atser q11EdgeS001G030082P06AtanRatio = q11EdgeS001G030082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P06AtanRatio q11EdgeS001G030082P06AtanDown q11EdgeS001G030082P06AtanUp q11EdgeS001G030082P06AtanH0 q11EdgeS001G030082P06AtanP6 q11EdgeS001G030082P06AtanSeries
    q11EdgeS001G030082P06AtanDown_exact q11EdgeS001G030082P06AtanUp_exact q11EdgeS001G030082P06AtanH0_exact q11EdgeS001G030082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06AtanDown = N3.frac (12141737647) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G030082P06AtanUp = N3.frac (97133901177) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P06AtanH0 = N3.frac (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_acc9202a303deecb
  have hBridge7 : q11EdgeS001G030082P06AtanP6 = N3.frac (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9834f8a930067380
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12141737647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12141737647 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12141737647 : Int) * (8311427640982527291087495975953110170337791966630672250088291373637687375361156945309422597814253885258119846871397 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (100915173888833951679401977462190884461928951428093801003815206445202052143439179504338936419713866311854532057196316122382859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanH0) = N3.frac (100915173888833951679401977462190884461928951428093801003815206445202052143439179504338936419713866311854532057196316122382859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12141737647 : Int) * (10265264291241776048622910890883523002212261348698936128502351247623259066344205676402317056125307144829775298657020731841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (124638145901375044628707699670566780327951077902500867260285427871284743878665512721485112518386853709817764150254617160653361318127 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) = N3.frac (124638145901375044628707699670566780327951077902500867260285427871284743878665512721485112518386853709817764150254617160653361318127) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (124638145901375044628707699670566780327951077902500867260285427871284743878665512721485112518386853709817764150254617160653361318127 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9587549684721157279131361513120521563688544454038528250791186759329595682974270209345008655260527208447520319250355166204104716779 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) / (13 : Rat)) = N3.frac (9587549684721157279131361513120521563688544454038528250791186759329595682974270209345008655260527208447520319250355166204104716779) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((100915173888833951679401977462190884461928951428093801003815206445202052143439179504338936419713866311854532057196316122382859 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (9587549684721157279131361513120521563688544454038528250791186759329595682974270209345008655260527208447520319250355166204104716779 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanH0) - ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) / (13 : Rat))) = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((100915173888833951679401977462190884461928951428093801003815206445202052143439179504338936419713866311854532057196316122382859 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (9587549684721157279131361513120521563688544454038528250791186759329595682974270209345008655260527208447520319250355166204104716779 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (1906233739142399002604215596523825493529802373677912772620328135462902252582623207637243373927937716549655373177359270894560587047873495237973386691 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanH0) + ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) / (13 : Rat))) = N3.frac (1906233739142399002604215596523825493529802373677912772620328135462902252582623207637243373927937716549655373177359270894560587047873495237973386691) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97133901177 : Int) * 137438953472 - (12141737647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G030082P06AtanUp - q11EdgeS001G030082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1906233739142399002604215596523825493529802373677912772620328135462902252582623207637243373927937716549655373177359270894560587047873495237973386691 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 481 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanH0) + ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P06AtanUp - q11EdgeS001G030082P06AtanDown)) = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P06AtanSeries.lo = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0f4cf38bef49c0d
  have hBridge52 : q11EdgeS001G030082P06AtanSeries.hi = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a6566f40db3fcfc
  have hInt53 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanH0) - ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) / (13 : Rat))) = q11EdgeS001G030082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanH0) + ((q11EdgeS001G030082P06AtanDown * q11EdgeS001G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P06AtanUp - q11EdgeS001G030082P06AtanDown)) = q11EdgeS001G030082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aa1dde0b147e428e : q11EdgeS001G030082P06AtanShifted.lo = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daf2878b36c0d464 : q11EdgeS001G030082P06AtanShifted.hi = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanShifted_exact : atanS q11EdgeS001G030082P06AtanReduced = q11EdgeS001G030082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P06AtanReduced q11EdgeS001G030082P06AtanRatio q11EdgeS001G030082P06AtanIndex q11EdgeS001G030082P06AtanSeries q11EdgeS001G030082P06AtanShifted
    q11EdgeS001G030082P06AtanIndex_exact q11EdgeS001G030082P06AtanRatio_exact q11EdgeS001G030082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06AtanSeries.lo = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0f4cf38bef49c0d
  have hBridge5 : q11EdgeS001G030082P06AtanSeries.hi = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a6566f40db3fcfc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * 1) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * 1 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P06AtanSeries.lo) = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * 1) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * 1 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P06AtanSeries.hi) = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P06AtanShifted.lo = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa1dde0b147e428e
  have hBridge17 : q11EdgeS001G030082P06AtanShifted.hi = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_daf2878b36c0d464
  have hInt18 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P06AtanSeries.lo) = q11EdgeS001G030082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P06AtanSeries.hi) = q11EdgeS001G030082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f60a81960afcb9a4 : q11EdgeS001G030082P06AtanPositive.lo = N3.frac (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d835d3511f929337 : q11EdgeS001G030082P06AtanPositive.hi = N3.frac (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P06AtanPositive_exact : atanP q11EdgeS001G030082P06AtanMagnitude = q11EdgeS001G030082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P06AtanMagnitude q11EdgeS001G030082P06AtanReduced q11EdgeS001G030082P06AtanShifted q11EdgeS001G030082P06AtanPositive
    q11EdgeS001G030082P06AtanReduced_exact q11EdgeS001G030082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06AtanMagnitude = N3.frac (280606079657975724561) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (280606079657975724561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255816561727975724560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P06AtanShifted.lo = N3.frac (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa1dde0b147e428e
  have hBridge24 : q11EdgeS001G030082P06AtanShifted.hi = N3.frac (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_daf2878b36c0d464
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) - (1906233739162074754007999017428148985673020621424282829767059050141616030240130357116250591149228747727180300948203350092730214442714881133622994371 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) = (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953 : Int) * 100000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P06AtanShifted.hi) = N3.frac (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) - (1906233739142332560884900478903881113194516448463476411007261648462124269658381053539160362235386955639674417723804729578748182086571700792286108221 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) = (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071 : Int) * 200000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P06AtanShifted.lo) = N3.frac (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P06AtanPositive.lo = N3.frac (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f60a81960afcb9a4
  have hBridge46 : q11EdgeS001G030082P06AtanPositive.hi = N3.frac (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d835d3511f929337
  have hInt47 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) = (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P06AtanShifted.hi) = q11EdgeS001G030082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) = (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P06AtanShifted.lo) = q11EdgeS001G030082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P06AtanValue_exact : atanI q11EdgeS001G030082P06AtanArgument = q11EdgeS001G030082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P06AtanArgument q11EdgeS001G030082P06AtanMagnitude q11EdgeS001G030082P06AtanPositive q11EdgeS001G030082P06AtanValue
    q11EdgeS001G030082P06AtanMagnitude_exact q11EdgeS001G030082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06AtanArgument = N3.frac (280606079657975724561) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (280606079657975724561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280606079657975724561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P06AtanPositive.lo = N3.frac (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f60a81960afcb9a4
  have hBridge10 : q11EdgeS001G030082P06AtanPositive.hi = N3.frac (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d835d3511f929337
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1630226440340 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) ≤ (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166596146536981540711963930354503745020523394954408525106622000910413280379600284715529849264841819759404134173489540363105567053959241564429592107228299450646528 rfl
  have hInt13 : (611799815597773517465047051976782404910233923641976094523712216793830809109075337130548156005022175816360477919114445914679657882489940281626705718428141692226953 : Int) * 1099511627776 < ((1630226440340 : Int)+1) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 246034267542490546451474271596840601957431185899401786696317561509551055062389151385119436895245753485407889612508763940358454084374418888844007892771700549353471 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P06AtanPositive.lo) = N3.frac (1630226440340) 1099511627776 := root129_rdn_cert (1630226440340 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1630226440342 : Int)-1) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) < (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167989532650892607453006217362699691275106053736197556481021384477737017981250846994531449237831800654583849374440179357544504516966474529902569493184969070084095 rfl
  have hInt17 : (611799815598150069917730827416859557225295044952651517788291728957428545676744616080821848320389810986814016617225953660702264455966730134239471192886594662462071 : Int) * 1099511627776 ≤ (1630226440342 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244640881428579479710431984588644655702848527117612755321918177942227317460738589106117836922255772590228174411558124945919516621367185923371030506815030929915904 rfl
  have hBridge18 : (rup q11EdgeS001G030082P06AtanPositive.hi) = N3.frac (1630226440342) 1099511627776 := root129_rup_cert (1630226440342 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P06AtanValue.lo = N3.frac (407556610085) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G030082P06AtanValue.hi = N3.frac (815113220171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630226440340 : Int) * 274877906944 = (407556610085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P06AtanPositive.lo) = q11EdgeS001G030082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630226440342 : Int) * 549755813888 = (815113220171 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P06AtanPositive.hi) = q11EdgeS001G030082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P06 : EV := ⟨⟨((-814322428337 : Rat) / 1099511627776), ((-407161214167 : Rat) / 549755813888)⟩, ⟨((186695010185 : Rat) / 549755813888), ((373390020371 : Rat) / 1099511627776)⟩, ⟨((407556610085 : Rat) / 274877906944), ((815113220171 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G030082P06AtU_exact : edge q11EdgeS001G030082P06U q11EdgeS001G030082Y = q11EdgeS001G030082P06 := by
  refine q11Edge082_exact q11EdgeS001G030082P06U q11EdgeS001G030082Y q11EdgeS001G030082P06LogArgument q11EdgeS001G030082P06AtanArgument q11EdgeS001G030082P06LogValue q11EdgeS001G030082P06AtanValue q11EdgeS001G030082P06
    q11EdgeS001G030082P06LogArgument_exact q11EdgeS001G030082P06AtanArgument_exact q11EdgeS001G030082P06LogValue_exact q11EdgeS001G030082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P06U = N3.frac (280606079657975724561) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (280606079657975724561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280606079657975724561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P06LogValue.lo = N3.frac (186695010185) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G030082P06LogValue.hi = N3.frac (373390020371) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186695010185 : Int) * (549755813888 : Int) = (186695010185 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) = N3.frac (186695010185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373390020371 : Int) * (1099511627776 : Int) = (373390020371 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) = N3.frac (373390020371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P06AtanValue.lo = N3.frac (407556610085) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G030082P06AtanValue.hi = N3.frac (815113220171) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186695010185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363060803703 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) - (1 : Rat)) = N3.frac (-363060803703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (280606079657975724561 : Int) * (-363060803703 : Int) * (110273273389776347481673564160000 : Int) = (-101877068804572705913180416849383 : Int) * 200585915790318445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) - (1 : Rat))) = N3.frac (-101877068804572705913180416849383) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (407556610085 : Int) * (86150994835762771470057472 : Int) = (15786143583112697381328125 : Int) * 40117183158063689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.lo) = N3.frac (15786143583112697381328125) (86150994835762771470057472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101877068804572705913180416849383 : Int) * 86150994835762771470057472 + (15786143583112697381328125 : Int) * 110273273389776347481673564160000) * (110273273389776347481673564160000 : Int) = (-81670805018188453265080416849383 : Int) * 110273273389776347481673564160000 * 86150994835762771470057472 := rfl
  have hBridge57 : ((q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.lo)) = N3.frac (-81670805018188453265080416849383) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373390020371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726121607405 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) - (1 : Rat)) = N3.frac (-726121607405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44109309355910538992669425664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (280606079657975724561 : Int) * (-726121607405 : Int) * (44109309355910538992669425664000 : Int) = (-40750827521772961149340571594841 : Int) * 200585915790318445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) - (1 : Rat))) = N3.frac (-40750827521772961149340571594841) (44109309355910538992669425664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (815113220171 : Int) * (172301989671525542940114944 : Int) = (31572287166264128384421875 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.hi) = N3.frac (31572287166264128384421875) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44109309355910538992669425664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44109309355910538992669425664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-40750827521772961149340571594841 : Int) * 172301989671525542940114944 + (31572287166264128384421875 : Int) * 44109309355910538992669425664000) * (44109309355910538992669425664000 : Int) = (-32668322007209344282928571594841 : Int) * 44109309355910538992669425664000 * 172301989671525542940114944 := rfl
  have hBridge77 : ((q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.hi)) = N3.frac (-32668322007209344282928571594841) (44109309355910538992669425664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110273273389776347481673564160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-814322428337 : Int) * 110273273389776347481673564160000 ≤ (-81670805018188453265080416849383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107863254386460221903251850657792 rfl
  have hInt80 : (-81670805018188453265080416849383 : Int) * 1099511627776 < ((-814322428337 : Int)+1) * 110273273389776347481673564160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2410019003316125578421713502207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.lo))) = N3.frac (-814322428337) 1099511627776 := root129_rdn_cert (-814322428337 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44109309355910538992669425664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-814322428334 : Int)-1) * 44109309355910538992669425664000 < (-32668322007209344282928571594841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27535157808878228036065515536383 rfl
  have hInt84 : (-32668322007209344282928571594841 : Int) * 1099511627776 ≤ (-814322428334 : Int) * 44109309355910538992669425664000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16574151547032310956603910127616 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.hi))) = N3.frac (-814322428334) 1099511627776 := root129_rup_cert (-814322428334 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P06.g.lo = N3.frac (-814322428337) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-814322428337 : Int) * 1099511627776 = (-814322428337 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.lo))) = q11EdgeS001G030082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P06.g.hi = N3.frac (-407161214167) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-814322428334 : Int) * 549755813888 = (-407161214167 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P06AtanValue.hi))) = q11EdgeS001G030082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P06.l.lo = N3.frac (186695010185) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186695010185 : Int) * 549755813888 = (186695010185 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.lo) = q11EdgeS001G030082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P06.l.hi = N3.frac (373390020371) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373390020371 : Int) * 1099511627776 = (373390020371 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P06LogValue.hi) = q11EdgeS001G030082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P06.a.lo = N3.frac (407556610085) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407556610085 : Int) * 274877906944 = (407556610085 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G030082P06AtanValue.lo = q11EdgeS001G030082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P06.a.hi = N3.frac (815113220171) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815113220171 : Int) * 549755813888 = (815113220171 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G030082P06AtanValue.hi = q11EdgeS001G030082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P06_exact : edge (q11EdgeS001G030082X - pinnedEdge 6) q11EdgeS001G030082Y = q11EdgeS001G030082P06 := by
  rw [q11EdgeS001G030082P06U_exact]
  exact q11EdgeS001G030082P06AtU_exact

end Li2Lean.P0.Q11Data
end
