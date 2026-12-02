/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G022.Coordinates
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
def q11EdgeS001G022082F03U : Rat := ((1848159208910803142181 : Rat) / 313219209776942845000)
def q11EdgeS001G022082F03LogArgument : Rat := ((3416871088979076309331515319102782901436761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082F03AtanArgument : Rat := ((1848159208910803142181 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082F03U_exact : q11EdgeS001G022082X + frequencyEdge 3 = q11EdgeS001G022082F03U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 2 + (7 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (1848159208910803142181 : Int) * 313219209776942845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G022082X + frequencyEdge 3) = N3.frac (1848159208910803142181) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082F03U = N3.frac (1848159208910803142181) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1848159208910803142181 : Int) * 313219209776942845000 = (1848159208910803142181 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X + frequencyEdge 3) = q11EdgeS001G022082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082F03LogArgument_exact : q11EdgeS001G022082F03U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082F03LogArgument := by
  have hBridge1 : q11EdgeS001G022082F03U = N3.frac (1848159208910803142181) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848159208910803142181 : Int) * (1848159208910803142181 : Int) * (98106273373292528301859394396694025000000 : Int) = (3415692461481805692623859069102782901436761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082F03U * q11EdgeS001G022082F03U) = N3.frac (3415692461481805692623859069102782901436761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03U ^ 2) = (q11EdgeS001G022082F03U * q11EdgeS001G022082F03U) := pow_two q11EdgeS001G022082F03U
  have hBridge8 : (q11EdgeS001G022082F03U ^ 2) = N3.frac (3415692461481805692623859069102782901436761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3415692461481805692623859069102782901436761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (3416871088979076309331515319102782901436761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082F03U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (3416871088979076309331515319102782901436761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082F03LogArgument = N3.frac (3416871088979076309331515319102782901436761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3416871088979076309331515319102782901436761 : Int) * 98106273373292528301859394396694025000000 = (3416871088979076309331515319102782901436761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082F03U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082F03AtanArgument_exact : q11EdgeS001G022082F03U / q11EdgeS001G022082Y = q11EdgeS001G022082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G022082F03U = N3.frac (1848159208910803142181) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1848159208910803142181 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (1848159208910803142181 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082F03U / q11EdgeS001G022082Y) = N3.frac (1848159208910803142181) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082F03AtanArgument = N3.frac (1848159208910803142181) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848159208910803142181 : Int) * 34331144712500000000 = (1848159208910803142181 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082F03U / q11EdgeS001G022082Y) = q11EdgeS001G022082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082F03LogK : Int := 5
def q11EdgeS001G022082F03LogDown : Rat := ((1196690003785 : Rat) / 1099511627776)
def q11EdgeS001G022082F03LogUp : Rat := ((598345001893 : Rat) / 549755813888)
def q11EdgeS001G022082F03LogY : Rat := ((97178376009 : Rat) / 2296201631561)
theorem q11EdgeS001G022082F03LogK_exact : logRed q11EdgeS001G022082F03LogArgument = q11EdgeS001G022082F03LogK := by
  have hBridge1 : q11EdgeS001G022082F03LogArgument = N3.frac (3416871088979076309331515319102782901436761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5967452910722499743093992017854922755159 : Int) * 3416871088979076309331515319102782901436761 + (207836019292141627084819634256120403128309 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082F03LogArgument.num = (3416871088979076309331515319102782901436761 : Int) ∧ q11EdgeS001G022082F03LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (-5967452910722499743093992017854922755159) (207836019292141627084819634256120403128309) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3416871088979076309331515319102782901436761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3416871088979076309331515319102782901436761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3416871088979076309331515319102782901436761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3139400747945360905659500620694208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3416871088979076309331515319102782901436761 : Int) * 1 * (3139400747945360905659500620694208800000000 : Int) = (3416871088979076309331515319102782901436761 : Int) * 98106273373292528301859394396694025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082F03LogArgument / pow2z (5 : Int)) = N3.frac (3416871088979076309331515319102782901436761) (3139400747945360905659500620694208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3139400747945360905659500620694208800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139400747945360905659500620694208799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3416871088979076309331515319102782901436761 : Int) * 3 ≤ (4 : Int) * 3139400747945360905659500620694208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2306989724844214694643456525468486495689717 rfl
  have hBridge42 : (q11EdgeS001G022082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3139400747945360905659500620694208800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139400747945360905659500620694208799999999 rfl
  have hInt45 : (2 : Int) * 3139400747945360905659500620694208800000000 ≤ (3416871088979076309331515319102782901436761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971811771046507116675544715919931104310283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G022082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3416871088979076309331515319102782901436761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G022082F03LogDown_exact : rdn (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK) = q11EdgeS001G022082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogArgument = N3.frac (3416871088979076309331515319102782901436761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139400747945360905659500620694208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3416871088979076309331515319102782901436761 : Int) * 1 * (3139400747945360905659500620694208800000000 : Int) = (3416871088979076309331515319102782901436761 : Int) * 98106273373292528301859394396694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK) = N3.frac (3416871088979076309331515319102782901436761) (3139400747945360905659500620694208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139400747945360905659500620694208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196690003785 : Int) * 3139400747945360905659500620694208800000000 ≤ (3416871088979076309331515319102782901436761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2772153711154081223618317610692948235073536 rfl
  have hInt18 : (3416871088979076309331515319102782901436761 : Int) * 1099511627776 < ((1196690003785 : Int)+1) * 3139400747945360905659500620694208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367247036791279682041183010001260564926463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK)) = N3.frac (1196690003785) 1099511627776 := root129_rdn_cert (1196690003785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F03LogDown = N3.frac (1196690003785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196690003785 : Int) * 1099511627776 = (1196690003785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK)) = q11EdgeS001G022082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F03LogUp_exact : rup (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK) = q11EdgeS001G022082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogArgument = N3.frac (3416871088979076309331515319102782901436761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139400747945360905659500620694208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3416871088979076309331515319102782901436761 : Int) * 1 * (3139400747945360905659500620694208800000000 : Int) = (3416871088979076309331515319102782901436761 : Int) * 98106273373292528301859394396694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK) = N3.frac (3416871088979076309331515319102782901436761) (3139400747945360905659500620694208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139400747945360905659500620694208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196690003786 : Int)-1) * 3139400747945360905659500620694208800000000 < (3416871088979076309331515319102782901436761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2772153711154081223618317610692948235073535 rfl
  have hInt18 : (3416871088979076309331515319102782901436761 : Int) * 1099511627776 ≤ (1196690003786 : Int) * 3139400747945360905659500620694208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367247036791279682041183010001260564926464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK)) = N3.frac (1196690003786) 1099511627776 := root129_rup_cert (1196690003786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F03LogUp = N3.frac (598345001893) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196690003786 : Int) * 549755813888 = (598345001893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082F03LogArgument / pow2z q11EdgeS001G022082F03LogK)) = q11EdgeS001G022082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F03LogY_exact : logCoordinate q11EdgeS001G022082F03LogDown = q11EdgeS001G022082F03LogY := by
  have hBridge1 : q11EdgeS001G022082F03LogDown = N3.frac (1196690003785) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196690003785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97178376009 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082F03LogDown - (1 : Rat)) = N3.frac (97178376009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196690003785 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296201631561 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082F03LogDown + (1 : Rat)) = N3.frac (2296201631561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97178376009 : Int) * 1099511627776 * (2296201631561 : Int) = (97178376009 : Int) * 1099511627776 * (2296201631561 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082F03LogDown - (1 : Rat)) / (q11EdgeS001G022082F03LogDown + (1 : Rat))) = N3.frac (97178376009) (2296201631561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082F03LogDown = ((q11EdgeS001G022082F03LogDown - (1 : Rat)) / (q11EdgeS001G022082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082F03LogDown = N3.frac (97178376009) (2296201631561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt23 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97178376009 : Int) * 2296201631561 = (97178376009 : Int) * 2296201631561 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082F03LogDown = q11EdgeS001G022082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082F03LogH0 : Rat := ((142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532 : Rat) / 142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035)
def q11EdgeS001G022082F03LogH1 : Rat := ((27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611 : Rat) / 81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505)
def q11EdgeS001G022082F03LogH2 : Rat := ((1027340012518811820380037966254492784817853387107739678819208838963234400032 : Rat) / 5130127649727878328715859045990209691202652996801908833435791516121311467635)
def q11EdgeS001G022082F03LogH3 : Rat := ((27838482273743408788519189616915675738026611203621 : Rat) / 194597889030715060518322265848873640723279057462887)
def q11EdgeS001G022082F03LogH4 : Rat := ((5280268544681009235016060 : Rat) / 47452877395050585521670489)
def q11EdgeS001G022082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F03LogP1 : Rat := ((9443636763746586768081 : Rat) / 5272541932783398391296721)
def q11EdgeS001G022082F03LogP2 : Rat := ((89182275325586106669195564925879632880422561 : Rat) / 27799698432959294359760323692696234389039865351841)
def q11EdgeS001G022082F03LogP3 : Rat := ((842205013939275058168693959955820707800653555462427503554587075441 : Rat) / 146575075706510809391881687028291705462932942765768823812451186174894613361)
def q11EdgeS001G022082F03LogP4 : Rat := ((7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721 : Rat) / 772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281)
def q11EdgeS001G022082F03LogP5 : Rat := ((75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401 : Rat) / 4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601)
def q11EdgeS001G022082F03LogP6 : Rat := ((709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481 : Rat) / 21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321)
theorem q11EdgeS001G022082F03LogH6_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 6 0 = q11EdgeS001G022082F03LogH6 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082F03LogH5_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 5 1 = q11EdgeS001G022082F03LogH5 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9443636763746586768081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5272541932783398391296721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH6)) = q11EdgeS001G022082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 5 0 q11EdgeS001G022082F03LogH6 q11EdgeS001G022082F03LogH5 q11EdgeS001G022082F03LogH6_exact hBridge32
theorem q11EdgeS001G022082F03LogH4_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 4 2 = q11EdgeS001G022082F03LogH4 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH4 = N3.frac (5280268544681009235016060) (47452877395050585521670489) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9443636763746586768081 : Int) * (1 : Int) * (5272541932783398391296721 : Int) = (858512433067871524371 : Int) * 5272541932783398391296721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH5) = N3.frac (858512433067871524371) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47452877395050585521670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5272541932783398391296721 + (858512433067871524371 : Int) * 9) * (47452877395050585521670489 : Int) = (5280268544681009235016060 : Int) * 9 * 5272541932783398391296721 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH5)) = N3.frac (5280268544681009235016060) (47452877395050585521670489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47452877395050585521670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47452877395050585521670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5280268544681009235016060 : Int) * 47452877395050585521670489 = (5280268544681009235016060 : Int) * 47452877395050585521670489 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH5)) = q11EdgeS001G022082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 4 1 q11EdgeS001G022082F03LogH5 q11EdgeS001G022082F03LogH4 q11EdgeS001G022082F03LogH5_exact hBridge32
theorem q11EdgeS001G022082F03LogH3_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 3 3 = q11EdgeS001G022082F03LogH3 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH3 = N3.frac (27838482273743408788519189616915675738026611203621) (194597889030715060518322265848873640723279057462887) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F03LogH4 = N3.frac (5280268544681009235016060) (47452877395050585521670489) := rfl
  have hInt19 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47452877395050585521670489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27799698432959294359760323692696234389039865351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9443636763746586768081 : Int) * (5280268544681009235016060 : Int) * (27799698432959294359760323692696234389039865351841 : Int) = (5540548683444918394123703459920192712392264540 : Int) * 5272541932783398391296721 * 47452877395050585521670489 := rfl
  have hBridge23 : ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH4) = N3.frac (5540548683444918394123703459920192712392264540) (27799698432959294359760323692696234389039865351841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27799698432959294359760323692696234389039865351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194597889030715060518322265848873640723279057462887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27799698432959294359760323692696234389039865351841 + (5540548683444918394123703459920192712392264540 : Int) * 7) * (194597889030715060518322265848873640723279057462887 : Int) = (27838482273743408788519189616915675738026611203621 : Int) * 7 * 27799698432959294359760323692696234389039865351841 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH4)) = N3.frac (27838482273743408788519189616915675738026611203621) (194597889030715060518322265848873640723279057462887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194597889030715060518322265848873640723279057462887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194597889030715060518322265848873640723279057462887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27838482273743408788519189616915675738026611203621 : Int) * 194597889030715060518322265848873640723279057462887 = (27838482273743408788519189616915675738026611203621 : Int) * 194597889030715060518322265848873640723279057462887 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH4)) = q11EdgeS001G022082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 3 2 q11EdgeS001G022082F03LogH4 q11EdgeS001G022082F03LogH3 q11EdgeS001G022082F03LogH4_exact hBridge32
theorem q11EdgeS001G022082F03LogH2_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 2 4 = q11EdgeS001G022082F03LogH2 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH2 = N3.frac (1027340012518811820380037966254492784817853387107739678819208838963234400032) (5130127649727878328715859045990209691202652996801908833435791516121311467635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F03LogH3 = N3.frac (27838482273743408788519189616915675738026611203621) (194597889030715060518322265848873640723279057462887) := rfl
  have hInt19 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194597889030715060518322265848873640723279057462887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1026025529945575665743171809198041938240530599360381766687158303224262293527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9443636763746586768081 : Int) * (27838482273743408788519189616915675738026611203621 : Int) * (1026025529945575665743171809198041938240530599360381766687158303224262293527 : Int) = (262896514647230927373231411290169315464557549471582426410107147794421301 : Int) * 5272541932783398391296721 * 194597889030715060518322265848873640723279057462887 := rfl
  have hBridge23 : ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH3) = N3.frac (262896514647230927373231411290169315464557549471582426410107147794421301) (1026025529945575665743171809198041938240530599360381766687158303224262293527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1026025529945575665743171809198041938240530599360381766687158303224262293527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5130127649727878328715859045990209691202652996801908833435791516121311467635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1026025529945575665743171809198041938240530599360381766687158303224262293527 + (262896514647230927373231411290169315464557549471582426410107147794421301 : Int) * 5) * (5130127649727878328715859045990209691202652996801908833435791516121311467635 : Int) = (1027340012518811820380037966254492784817853387107739678819208838963234400032 : Int) * 5 * 1026025529945575665743171809198041938240530599360381766687158303224262293527 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH3)) = N3.frac (1027340012518811820380037966254492784817853387107739678819208838963234400032) (5130127649727878328715859045990209691202652996801908833435791516121311467635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5130127649727878328715859045990209691202652996801908833435791516121311467635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5130127649727878328715859045990209691202652996801908833435791516121311467635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1027340012518811820380037966254492784817853387107739678819208838963234400032 : Int) * 5130127649727878328715859045990209691202652996801908833435791516121311467635 = (1027340012518811820380037966254492784817853387107739678819208838963234400032 : Int) * 5130127649727878328715859045990209691202652996801908833435791516121311467635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH3)) = q11EdgeS001G022082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 2 3 q11EdgeS001G022082F03LogH3 q11EdgeS001G022082F03LogH2 q11EdgeS001G022082F03LogH3_exact hBridge32
theorem q11EdgeS001G022082F03LogH1_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 1 5 = q11EdgeS001G022082F03LogH1 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH1 = N3.frac (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611) (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F03LogH2 = N3.frac (1027340012518811820380037966254492784817853387107739678819208838963234400032) (5130127649727878328715859045990209691202652996801908833435791516121311467635) := rfl
  have hInt19 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5130127649727878328715859045990209691202652996801908833435791516121311467635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27048813153721780625492094610299575916725183121109552444340700324065813978444785829830139235273124835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9443636763746586768081 : Int) * (1027340012518811820380037966254492784817853387107739678819208838963234400032 : Int) * (27048813153721780625492094610299575916725183121109552444340700324065813978444785829830139235273124835 : Int) = (9701825911090529995686592966648434311018146414197815217279759381158465282911393133918331962978592 : Int) * 5272541932783398391296721 * 5130127649727878328715859045990209691202652996801908833435791516121311467635 := rfl
  have hBridge23 : ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH2) = N3.frac (9701825911090529995686592966648434311018146414197815217279759381158465282911393133918331962978592) (27048813153721780625492094610299575916725183121109552444340700324065813978444785829830139235273124835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27048813153721780625492094610299575916725183121109552444340700324065813978444785829830139235273124835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27048813153721780625492094610299575916725183121109552444340700324065813978444785829830139235273124835 + (9701825911090529995686592966648434311018146414197815217279759381158465282911393133918331962978592 : Int) * 3) * (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 : Int) = (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611 : Int) * 3 * 27048813153721780625492094610299575916725183121109552444340700324065813978444785829830139235273124835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH2)) = N3.frac (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611) (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611 : Int) * 81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 = (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611 : Int) * 81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH2)) = q11EdgeS001G022082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 1 4 q11EdgeS001G022082F03LogH2 q11EdgeS001G022082F03LogH1 q11EdgeS001G022082F03LogH2_exact hBridge32
theorem q11EdgeS001G022082F03LogH0_exact : hsum (q11EdgeS001G022082F03LogY ^ 2) 0 6 = q11EdgeS001G022082F03LogH0 := by
  have hBridge1 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt2 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge6 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge8 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F03LogH0 = N3.frac (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532) (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F03LogH1 = N3.frac (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611) (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505) := rfl
  have hInt19 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9443636763746586768081 : Int) * (27077918631455052215479154389199521219658237560352145889992539602209289374293520009231894231162060611 : Int) * (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) = (85238009291249198347200620676657029802740808893595393005408243855806526219332795811055969859961066998060917780503574052497 : Int) * 5272541932783398391296721 * 81146439461165341876476283830898727750175549363328657333022100972197441935334357489490417705819374505 := rfl
  have hBridge23 : ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH1) = N3.frac (85238009291249198347200620676657029802740808893595393005408243855806526219332795811055969859961066998060917780503574052497) (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 + (85238009291249198347200620676657029802740808893595393005408243855806526219332795811055969859961066998060917780503574052497 : Int) * 1) * (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) = (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532 : Int) * 1 * 142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH1)) = N3.frac (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532) (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532 : Int) * 142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 = (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532 : Int) * 142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F03LogY ^ 2) * q11EdgeS001G022082F03LogH1)) = q11EdgeS001G022082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 0 5 q11EdgeS001G022082F03LogH1 q11EdgeS001G022082F03LogH0 q11EdgeS001G022082F03LogH1_exact hBridge32
theorem q11EdgeS001G022082F03LogP0_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F03LogP0 := by
  have hBridge1 : q11EdgeS001G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082F03LogP1_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F03LogP1 := by
  have hBridge1 : q11EdgeS001G022082F03LogP1 = N3.frac (9443636763746586768081) (5272541932783398391296721) := rfl
  have hBridge2 : q11EdgeS001G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt4 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge8 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge10 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9443636763746586768081 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 1 * 5272541932783398391296721 := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogP0 * (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9443636763746586768081 : Int) * 5272541932783398391296721 = (9443636763746586768081 : Int) * 5272541932783398391296721 := rfl
  have hBridge19 : (q11EdgeS001G022082F03LogP0 * (q11EdgeS001G022082F03LogY ^ 2)) = q11EdgeS001G022082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 0 q11EdgeS001G022082F03LogP0 q11EdgeS001G022082F03LogP1 q11EdgeS001G022082F03LogP0_exact hBridge19
theorem q11EdgeS001G022082F03LogP2_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F03LogP2 := by
  have hBridge1 : q11EdgeS001G022082F03LogP2 = N3.frac (89182275325586106669195564925879632880422561) (27799698432959294359760323692696234389039865351841) := rfl
  have hBridge2 : q11EdgeS001G022082F03LogP1 = N3.frac (9443636763746586768081) (5272541932783398391296721) := rfl
  have hBridge3 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt4 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge8 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge10 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge9.trans hBridge8
  have hInt11 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27799698432959294359760323692696234389039865351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9443636763746586768081 : Int) * (9443636763746586768081 : Int) * (27799698432959294359760323692696234389039865351841 : Int) = (89182275325586106669195564925879632880422561 : Int) * 5272541932783398391296721 * 5272541932783398391296721 := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogP1 * (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (89182275325586106669195564925879632880422561) (27799698432959294359760323692696234389039865351841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27799698432959294359760323692696234389039865351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27799698432959294359760323692696234389039865351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89182275325586106669195564925879632880422561 : Int) * 27799698432959294359760323692696234389039865351841 = (89182275325586106669195564925879632880422561 : Int) * 27799698432959294359760323692696234389039865351841 := rfl
  have hBridge19 : (q11EdgeS001G022082F03LogP1 * (q11EdgeS001G022082F03LogY ^ 2)) = q11EdgeS001G022082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 1 q11EdgeS001G022082F03LogP1 q11EdgeS001G022082F03LogP2 q11EdgeS001G022082F03LogP1_exact hBridge19
theorem q11EdgeS001G022082F03LogP3_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F03LogP3 := by
  have hBridge1 : q11EdgeS001G022082F03LogP3 = N3.frac (842205013939275058168693959955820707800653555462427503554587075441) (146575075706510809391881687028291705462932942765768823812451186174894613361) := rfl
  have hBridge2 : q11EdgeS001G022082F03LogP2 = N3.frac (89182275325586106669195564925879632880422561) (27799698432959294359760323692696234389039865351841) := rfl
  have hBridge3 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt4 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge8 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge10 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge9.trans hBridge8
  have hInt11 : (27799698432959294359760323692696234389039865351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146575075706510809391881687028291705462932942765768823812451186174894613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89182275325586106669195564925879632880422561 : Int) * (9443636763746586768081 : Int) * (146575075706510809391881687028291705462932942765768823812451186174894613361 : Int) = (842205013939275058168693959955820707800653555462427503554587075441 : Int) * 27799698432959294359760323692696234389039865351841 * 5272541932783398391296721 := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogP2 * (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (842205013939275058168693959955820707800653555462427503554587075441) (146575075706510809391881687028291705462932942765768823812451186174894613361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146575075706510809391881687028291705462932942765768823812451186174894613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146575075706510809391881687028291705462932942765768823812451186174894613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (842205013939275058168693959955820707800653555462427503554587075441 : Int) * 146575075706510809391881687028291705462932942765768823812451186174894613361 = (842205013939275058168693959955820707800653555462427503554587075441 : Int) * 146575075706510809391881687028291705462932942765768823812451186174894613361 := rfl
  have hBridge19 : (q11EdgeS001G022082F03LogP2 * (q11EdgeS001G022082F03LogY ^ 2)) = q11EdgeS001G022082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 2 q11EdgeS001G022082F03LogP2 q11EdgeS001G022082F03LogP3 q11EdgeS001G022082F03LogP2_exact hBridge19
theorem q11EdgeS001G022082F03LogP4_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F03LogP4 := by
  have hBridge1 : q11EdgeS001G022082F03LogP4 = N3.frac (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721) (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281) := rfl
  have hBridge2 : q11EdgeS001G022082F03LogP3 = N3.frac (842205013939275058168693959955820707800653555462427503554587075441) (146575075706510809391881687028291705462932942765768823812451186174894613361) := rfl
  have hBridge3 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt4 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge8 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge10 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge9.trans hBridge8
  have hInt11 : (146575075706510809391881687028291705462932942765768823812451186174894613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (842205013939275058168693959955820707800653555462427503554587075441 : Int) * (9443636763746586768081 : Int) * (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 : Int) = (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721 : Int) * 146575075706510809391881687028291705462932942765768823812451186174894613361 * 5272541932783398391296721 := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogP3 * (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721) (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721 : Int) * 772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 = (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721 : Int) * 772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 := rfl
  have hBridge19 : (q11EdgeS001G022082F03LogP3 * (q11EdgeS001G022082F03LogY ^ 2)) = q11EdgeS001G022082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 3 q11EdgeS001G022082F03LogP3 q11EdgeS001G022082F03LogP4 q11EdgeS001G022082F03LogP3_exact hBridge19
theorem q11EdgeS001G022082F03LogP5_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F03LogP5 := by
  have hBridge1 : q11EdgeS001G022082F03LogP5 = N3.frac (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401) (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601) := rfl
  have hBridge2 : q11EdgeS001G022082F03LogP4 = N3.frac (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721) (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281) := rfl
  have hBridge3 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt4 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge8 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge10 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge9.trans hBridge8
  have hInt11 : (772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7953478232248644508309378656005096794079134607572423641382667116224866341498989917798721 : Int) * (9443636763746586768081 : Int) * (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 : Int) = (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401 : Int) * 772823232963479446442631274579987883335005232031701498409734294973308970812708166566575406722089281 * 5272541932783398391296721 := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogP4 * (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401) (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401 : Int) * 4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 = (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401 : Int) * 4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 := rfl
  have hBridge19 : (q11EdgeS001G022082F03LogP4 * (q11EdgeS001G022082F03LogY ^ 2)) = q11EdgeS001G022082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 4 q11EdgeS001G022082F03LogP4 q11EdgeS001G022082F03LogP5 q11EdgeS001G022082F03LogP4_exact hBridge19
theorem q11EdgeS001G022082F03LogP6_exact : (q11EdgeS001G022082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F03LogP6 := by
  have hBridge1 : q11EdgeS001G022082F03LogP6 = N3.frac (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481) (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321) := rfl
  have hBridge2 : q11EdgeS001G022082F03LogP5 = N3.frac (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401) (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601) := rfl
  have hBridge3 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hInt4 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge8 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge10 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge9.trans hBridge8
  have hInt11 : (4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75109759433721513044005607866189051159987244989451633567996537325332384365815373074636279001635473969265424401 : Int) * (9443636763746586768081 : Int) * (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 : Int) = (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481 : Int) * 4074742902429178483449242470250476402075884792355323101153818089525381775131012332120426052751503152618287040151731924547601 * 5272541932783398391296721 := rfl
  have hBridge15 : (q11EdgeS001G022082F03LogP5 * (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481) (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481 : Int) * 21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 = (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481 : Int) * 21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 := rfl
  have hBridge19 : (q11EdgeS001G022082F03LogP5 * (q11EdgeS001G022082F03LogY ^ 2)) = q11EdgeS001G022082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03LogY ^ 2) 5 q11EdgeS001G022082F03LogP5 q11EdgeS001G022082F03LogP6 q11EdgeS001G022082F03LogP5_exact hBridge19
def q11EdgeS001G022082F03LogPositive : QI := ⟨((1951869100953 : Rat) / 549755813888), ((975934550477 : Rat) / 274877906944)⟩
theorem q11EdgeS001G022082F03LogPositive_exact : logPos q11EdgeS001G022082F03LogArgument q11EdgeS001G022082F03LogK = q11EdgeS001G022082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082F03LogArgument q11EdgeS001G022082F03LogK q11EdgeS001G022082F03LogDown q11EdgeS001G022082F03LogUp q11EdgeS001G022082F03LogY q11EdgeS001G022082F03LogH0 q11EdgeS001G022082F03LogP6 q11EdgeS001G022082F03LogPositive
    q11EdgeS001G022082F03LogDown_exact q11EdgeS001G022082F03LogUp_exact q11EdgeS001G022082F03LogY_exact q11EdgeS001G022082F03LogH0_exact q11EdgeS001G022082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03LogDown = N3.frac (1196690003785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082F03LogUp = N3.frac (598345001893) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082F03LogY = N3.frac (97178376009) (2296201631561) := rfl
  have hBridge7 : q11EdgeS001G022082F03LogH0 = N3.frac (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532) (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035) := rfl
  have hBridge8 : q11EdgeS001G022082F03LogP6 = N3.frac (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481) (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196690003785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196690003784 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296201631561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296201631560 rfl
  have hInt15 : (0 : Int) * 2296201631561 ≤ (97178376009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97178376009 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G022082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97178376009 : Int) * (142701239594312496119070687079443331102458708541329903933389041377244168655804764420025967816162571408638107323091120933218532 : Int) * (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) = (13867474718246498365706404464656122084282216883025897321354728352637893037836407497302948309983178951820946784049445398217601481262998788 : Int) * 2296201631561 * 142616001585021246920723486458766674072655967732436308540383633133388362129585431624214911846302610341640046405310617359166035 := rfl
  have hBridge21 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0) = N3.frac (13867474718246498365706404464656122084282216883025897321354728352637893037836407497302948309983178951820946784049445398217601481262998788) (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13867474718246498365706404464656122084282216883025897321354728352637893037836407497302948309983178951820946784049445398217601481262998788 : Int) * (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) = (27734949436492996731412808929312244168564433766051794642709456705275786075672814994605896619966357903641893568098890796435202962525997576 : Int) * 1 * 327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) = N3.frac (27734949436492996731412808929312244168564433766051794642709456705275786075672814994605896619966357903641893568098890796435202962525997576) (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49332176374408772038330829242776606289070788877383847600545223441414450822502709278227057752227857402398049423376593111379237931754196271878861229911051840407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97178376009 : Int) * (709309285504454495033318940373030339349801255813155835274994816184207021547379486530955259435507666635507327802075331892201425344481 : Int) * (49332176374408772038330829242776606289070788877383847600545223441414450822502709278227057752227857402398049423376593111379237931754196271878861229911051840407081 : Int) = (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * 2296201631561 * 21484252818369375249009049122168544323072225669079462908974671288124200548425197408354476517720492846369227640603246485979356336899918074693679716321 := rfl
  have hBridge31 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) = N3.frac (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329) (49332176374408772038330829242776606289070788877383847600545223441414450822502709278227057752227857402398049423376593111379237931754196271878861229911051840407081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296201631561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97178376009 : Int) * (97178376009 : Int) * (5272541932783398391296721 : Int) = (9443636763746586768081 : Int) * 2296201631561 * 2296201631561 := rfl
  have hBridge36 : (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) = N3.frac (9443636763746586768081) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G022082F03LogY ^ 2) = (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogY) := pow_two q11EdgeS001G022082F03LogY
  have hBridge38 : (q11EdgeS001G022082F03LogY ^ 2) = N3.frac (9443636763746586768081) (5272541932783398391296721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5272541932783398391296721 - (9443636763746586768081 : Int) * 1) * (5272541932783398391296721 : Int) = (5263098296019651804528640 : Int) * 1 * 5272541932783398391296721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2)) = N3.frac (5263098296019651804528640) (5272541932783398391296721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49332176374408772038330829242776606289070788877383847600545223441414450822502709278227057752227857402398049423376593111379237931754196271878861229911051840407081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5272541932783398391296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49243817635799544911476911759072684638265331995027329202019403898145008638067022897261753379998658554575419361988184321553472829650610837473512729455459607511040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5263098296019651804528640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * 5272541932783398391296721 * (49243817635799544911476911759072684638265331995027329202019403898145008638067022897261753379998658554575419361988184321553472829650610837473512729455459607511040 : Int) = (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * 49332176374408772038330829242776606289070788877383847600545223441414450822502709278227057752227857402398049423376593111379237931754196271878861229911051840407081 * (5263098296019651804528640 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))) = N3.frac (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329) (49243817635799544911476911759072684638265331995027329202019403898145008638067022897261753379998658554575419361988184321553472829650610837473512729455459607511040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49243817635799544911476911759072684638265331995027329202019403898145008638067022897261753379998658554575419361988184321553472829650610837473512729455459607511040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * (24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 : Int) = (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * 1 * 49243817635799544911476911759072684638265331995027329202019403898145008638067022897261753379998658554575419361988184321553472829650610837473512729455459607511040 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2)))) = N3.frac (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329) (24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G022082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G022082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G022082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G022082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598345001893 : Int) * 1099511627776 - (1196690003785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G022082F03LogUp - q11EdgeS001G022082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196690003785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196690003785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196690003785 : Int) = (1 : Int) * 1099511627776 * (1196690003785 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G022082F03LogUp - q11EdgeS001G022082F03LogDown) / q11EdgeS001G022082F03LogDown) = N3.frac (1) (1196690003785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((27734949436492996731412808929312244168564433766051794642709456705275786075672814994605896619966357903641893568098890796435202962525997576 : Int) * 24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 - (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * 327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635) * (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) = (14597176511939748829290328709779202829730340155447894619580755321868732424836076097098598825149841836605559941717623094344973664313074651442564675695758249563361 : Int) * 327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 * 24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) = N3.frac (14597176511939748829290328709779202829730340155447894619580755321868732424836076097098598825149841836605559941717623094344973664313074651442564675695758249563361) (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G022082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14597176511939748829290328709779202829730340155447894619580755321868732424836076097098598825149841836605559941717623094344973664313074651442564675695758249563361 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640) * (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 : Int) = (11671608165960972960333624447431338650793628783624760482678926336168296645578858048615568941946482700809148849341882875363829423470012275288093009177994905688019396925182470813 : Int) * 172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogK : Rat) * L2.lo)) = N3.frac (11671608165960972960333624447431338650793628783624760482678926336168296645578858048615568941946482700809148849341882875363829423470012275288093009177994905688019396925182470813) (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((27734949436492996731412808929312244168564433766051794642709456705275786075672814994605896619966357903641893568098890796435202962525997576 : Int) * 24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 + (68929524453427012162778090970791793040099855016831254809265912162674708547429208750718521219379909114107555051624896133163819566891716970956329 : Int) * 327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635) * (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) = (14597176511939749794303671057757373108623613746532997180978725557506299754558846374544518489158764346664857013036350691850744387061620515736038612179795842951967 : Int) * 327475095526231949238215916829152327157446149763863621171944896857747215866203572604058686817185840731807106172449992675113218705295230635 * 24621908817899772455738455879536342319132665997513664601009701949072504319033511448630876689999329277287709680994092160776736414825305418736756364727729803755520 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) = N3.frac (14597176511939749794303671057757373108623613746532997180978725557506299754558846374544518489158764346664857013036350691850744387061620515736038612179795842951967) (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196690003785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14597176511939749794303671057757373108623613746532997180978725557506299754558846374544518489158764346664857013036350691850744387061620515736038612179795842951967 : Int) * 1196690003785 + (1 : Int) * 172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640) * (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) = (14597176512083774864438930412083232382983203149622254023845097384761353734689981602077871106734474413019495811546162017597030206426489720465540152286251119799071 : Int) * 172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 * 1196690003785 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogUp - q11EdgeS001G022082F03LogDown) / q11EdgeS001G022082F03LogDown)) = N3.frac (14597176512083774864438930412083232382983203149622254023845097384761353734689981602077871106734474413019495811546162017597030206426489720465540152286251119799071) (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G022082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14597176512083774864438930412083232382983203149622254023845097384761353734689981602077871106734474413019495811546162017597030206426489720465540152286251119799071 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640) * (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 : Int) = (11671608165963720038962362250145314968947080873887328601450173920946235480167657431267790811086169389749502558638653265835423783458190686669817581380856282639074856381921334627 : Int) * 172353361725298407190169191156754396233928661982595652207067913643507530233234580140416136829995304941013967766958645125437154903777137931157294553094108626288640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogUp - q11EdgeS001G022082F03LogDown) / q11EdgeS001G022082F03LogDown)) + ((q11EdgeS001G022082F03LogK : Rat) * L2.hi)) = N3.frac (11671608165963720038962362250145314968947080873887328601450173920946235480167657431267790811086169389749502558638653265835423783458190686669817581380856282639074856381921334627) (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903738201906 : Int) * 3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 ≤ (11671608165960972960333624447431338650793628783624760482678926336168296645578858048615568941946482700809148849341882875363829423470012275288093009177994905688019396925182470813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1783896813163006759834081866982895980925375432725111404141968246708264217244814828864890603530893998243408211319123307912005647346577003301994938639399937869227769423240101888 rfl
  have hInt114 : (11671608165960972960333624447431338650793628783624760482678926336168296645578858048615568941946482700809148849341882875363829423470012275288093009177994905688019396925182470813 : Int) * 1099511627776 < ((3903738201906 : Int)+1) * 3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503482675310855071643449397451048649390951890856501224929609085664544815829270027939311225044150727956961962458621846000293602374514036949876066477904074930772230576759898111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogK : Rat) * L2.lo))) = N3.frac (3903738201906) 1099511627776 := root129_rdn_cert (3903738201906 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903738201908 : Int)-1) * 3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 < (11671608165963720038962362250145314968947080873887328601450173920946235480167657431267790811086169389749502558638653265835423783458190686669817581380856282639074856381921334627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1516962219401308362706202720966317668834999621400031700570478427230676021619093412942860854403932754134554324683213194582675613047235643915478589857812033599748574115163799551 rfl
  have hInt118 : (11671608165963720038962362250145314968947080873887328601450173920946235480167657431267790811086169389749502558638653265835423783458190686669817581380856282639074856381921334627 : Int) * 1099511627776 ≤ (3903738201908 : Int) * 3287379488473861831477531264433944630316327323581612629071577332372809033074084856804201828575044726200370173777745153912299249721091040251871005117304012800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1770417269072553468771328543467626961481327702181580928501098905142133011454991443861340974171111972065815849094531959329623636673855396336392415259491979200251425884836200448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogUp - q11EdgeS001G022082F03LogDown) / q11EdgeS001G022082F03LogDown)) + ((q11EdgeS001G022082F03LogK : Rat) * L2.hi))) = N3.frac (3903738201908) 1099511627776 := root129_rup_cert (3903738201908 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G022082F03LogPositive.lo = N3.frac (1951869100953) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G022082F03LogPositive.hi = N3.frac (975934550477) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903738201906 : Int) * 549755813888 = (1951869100953 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogK : Rat) * L2.lo))) = q11EdgeS001G022082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903738201908 : Int) * 274877906944 = (975934550477 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F03LogY * q11EdgeS001G022082F03LogP6) / ((1 : Rat) - (q11EdgeS001G022082F03LogY ^ 2))))) + ((q11EdgeS001G022082F03LogUp - q11EdgeS001G022082F03LogDown) / q11EdgeS001G022082F03LogDown)) + ((q11EdgeS001G022082F03LogK : Rat) * L2.hi))) = q11EdgeS001G022082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G022082F03LogValue : QI := ⟨((1951869100953 : Rat) / 549755813888), ((975934550477 : Rat) / 274877906944)⟩
theorem q11EdgeS001G022082F03LogValue_exact : logI q11EdgeS001G022082F03LogArgument = q11EdgeS001G022082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082F03LogArgument q11EdgeS001G022082F03LogK q11EdgeS001G022082F03LogPositive q11EdgeS001G022082F03LogValue q11EdgeS001G022082F03LogK_exact q11EdgeS001G022082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03LogArgument = N3.frac (3416871088979076309331515319102782901436761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (3416871088979076309331515319102782901436761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3416871088979076309331515319102782901436760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F03LogPositive.lo = N3.frac (1951869100953) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G022082F03LogPositive.hi = N3.frac (975934550477) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G022082F03LogValue.lo = N3.frac (1951869100953) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G022082F03LogValue.hi = N3.frac (975934550477) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1951869100953 : Int) * 549755813888 = (1951869100953 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G022082F03LogPositive.lo = q11EdgeS001G022082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (975934550477 : Int) * 274877906944 = (975934550477 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G022082F03LogPositive.hi = q11EdgeS001G022082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082F03AtanMagnitude : Rat := ((1848159208910803142181 : Rat) / 34331144712500000000)
def q11EdgeS001G022082F03AtanReduced : Rat := ((34331144712500000000 : Rat) / 1848159208910803142181)
def q11EdgeS001G022082F03AtanRatio : Rat := ((34331144712500000000 : Rat) / 1848159208910803142181)
def q11EdgeS001G022082F03AtanDown : Rat := ((10212186435 : Rat) / 549755813888)
def q11EdgeS001G022082F03AtanUp : Rat := ((20424372871 : Rat) / 1099511627776)
def q11EdgeS001G022082F03AtanIndex : Nat := 0
theorem q11EdgeS001G022082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082F03AtanArgument = q11EdgeS001G022082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082F03AtanArgument = N3.frac (1848159208910803142181) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (1848159208910803142181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848159208910803142181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082F03AtanMagnitude = N3.frac (1848159208910803142181) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1848159208910803142181 : Int) * 34331144712500000000 = (1848159208910803142181 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082F03AtanArgument = q11EdgeS001G022082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082F03AtanMagnitude = q11EdgeS001G022082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G022082F03AtanMagnitude = N3.frac (1848159208910803142181) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (1848159208910803142181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813828064198303142180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (1848159208910803142181 : Int) = (34331144712500000000 : Int) * 1 * (1848159208910803142181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082F03AtanMagnitude) = N3.frac (34331144712500000000) (1848159208910803142181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082F03AtanReduced = N3.frac (34331144712500000000) (1848159208910803142181) := rfl
  have hInt14 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 1848159208910803142181 = (34331144712500000000 : Int) * 1848159208910803142181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082F03AtanMagnitude) = q11EdgeS001G022082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082F03AtanIndex_exact : atIdx q11EdgeS001G022082F03AtanReduced = q11EdgeS001G022082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G022082F03AtanReduced = N3.frac (34331144712500000000) (1848159208910803142181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1848159208910803142181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848159208910803142180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 1848159208910803142181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573510051210803142180 rfl
  have hBridge13 : q11EdgeS001G022082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082F03AtanIndex]
theorem q11EdgeS001G022082F03AtanRatio_exact : (q11EdgeS001G022082F03AtanReduced - (q11EdgeS001G022082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082F03AtanReduced * ((q11EdgeS001G022082F03AtanIndex : Rat) / 4)) = q11EdgeS001G022082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G022082F03AtanReduced = N3.frac (34331144712500000000) (1848159208910803142181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 1848159208910803142181) * (1848159208910803142181 : Int) = (34331144712500000000 : Int) * 1848159208910803142181 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082F03AtanReduced - ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (1848159208910803142181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1848159208910803142181 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082F03AtanReduced * ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082F03AtanReduced * ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (1848159208910803142181 : Int) = (34331144712500000000 : Int) * 1848159208910803142181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F03AtanReduced - ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F03AtanReduced * ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (1848159208910803142181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082F03AtanRatio = N3.frac (34331144712500000000) (1848159208910803142181) := rfl
  have hInt35 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1848159208910803142181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 1848159208910803142181 = (34331144712500000000 : Int) * 1848159208910803142181 := rfl
  have hBridge38 : ((q11EdgeS001G022082F03AtanReduced - ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F03AtanReduced * ((q11EdgeS001G022082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082F03AtanDown_exact : rdn q11EdgeS001G022082F03AtanRatio = q11EdgeS001G022082F03AtanDown := by
  have hBridge1 : q11EdgeS001G022082F03AtanRatio = N3.frac (34331144712500000000) (1848159208910803142181) := rfl
  have hInt2 : 0 < (1848159208910803142181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20424372870 : Int) * 1848159208910803142181 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335820587327630970530 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((20424372870 : Int)+1) * 1848159208910803142181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512338621583172171650 rfl
  have hBridge5 : (rdn q11EdgeS001G022082F03AtanRatio) = N3.frac (20424372870) 1099511627776 := root129_rdn_cert (20424372870 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20424372870 : Int) * 549755813888 = (10212186435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082F03AtanRatio) = q11EdgeS001G022082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082F03AtanUp_exact : rup q11EdgeS001G022082F03AtanRatio = q11EdgeS001G022082F03AtanUp := by
  have hBridge1 : q11EdgeS001G022082F03AtanRatio = N3.frac (34331144712500000000) (1848159208910803142181) := rfl
  have hInt2 : 0 < (1848159208910803142181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20424372871 : Int)-1) * 1848159208910803142181 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335820587327630970529 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (20424372871 : Int) * 1848159208910803142181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1512338621583172171651 rfl
  have hBridge5 : (rup q11EdgeS001G022082F03AtanRatio) = N3.frac (20424372871) 1099511627776 := root129_rup_cert (20424372871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F03AtanUp = N3.frac (20424372871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20424372871 : Int) * 1099511627776 = (20424372871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082F03AtanRatio) = q11EdgeS001G022082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082F03AtanH0 : Rat := ((17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043 : Rat) / (7 * 2 ^ 390))
def q11EdgeS001G022082F03AtanH1 : Rat := ((58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967 : Rat) / (21 * 2 ^ 312))
def q11EdgeS001G022082F03AtanH2 : Rat := ((193201279808028542961929397333878604978806673909537951037680378579541663 : Rat) / (35 * 2 ^ 234))
def q11EdgeS001G022082F03AtanH3 : Rat := ((91319344211222633769880581883561051255526553861 : Rat) / (7 * 2 ^ 156))
def q11EdgeS001G022082F03AtanH4 : Rat := ((302146127743107404396269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G022082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F03AtanP1 : Rat := ((104288751783198009225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082F03AtanP2 : Rat := ((10876143748497485948922577604003185100625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082F03AtanP3 : Rat := ((1134259455745435068121345494135637587276855530743681303265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082F03AtanP4 : Rat := ((118290502837980944890431771757023520301212024990016064856006232949865991375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082F03AtanP5 : Rat := ((12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082F03AtanP6 : Rat := ((1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082F03AtanH6_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 6 0 = q11EdgeS001G022082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082F03AtanH5_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 5 1 = q11EdgeS001G022082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-104288751783198009225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH6)) = q11EdgeS001G022082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F03AtanDown ^ 2) 5 0 q11EdgeS001G022082F03AtanH6 q11EdgeS001G022082F03AtanH5 q11EdgeS001G022082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dad5783e9f722e08 : q11EdgeS001G022082F03AtanH4 = N3.frac (302146127743107404396269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanH4_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 4 2 = q11EdgeS001G022082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH4 = N3.frac (302146127743107404396269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dad5783e9f722e08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-104288751783198009225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-9480795616654364475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH5) = N3.frac (-9480795616654364475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-9480795616654364475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302146127743107404396269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH5)) = N3.frac (302146127743107404396269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302146127743107404396269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302146127743107404396269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH5)) = q11EdgeS001G022082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F03AtanDown ^ 2) 4 1 q11EdgeS001G022082F03AtanH5 q11EdgeS001G022082F03AtanH4 q11EdgeS001G022082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90fe49109780f751 : q11EdgeS001G022082F03AtanH3 = N3.frac (91319344211222633769880581883561051255526553861) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanH3_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 3 3 = q11EdgeS001G022082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH3 = N3.frac (91319344211222633769880581883561051255526553861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90fe49109780f751
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F03AtanH4 = N3.frac (302146127743107404396269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dad5783e9f722e08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-104288751783198009225 : Int) * (302146127743107404396269 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-3501160279828373978531451600948210424175725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH4) = N3.frac (-3501160279828373978531451600948210424175725) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-3501160279828373978531451600948210424175725 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91319344211222633769880581883561051255526553861 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH4)) = N3.frac (91319344211222633769880581883561051255526553861) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91319344211222633769880581883561051255526553861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91319344211222633769880581883561051255526553861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH4)) = q11EdgeS001G022082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F03AtanDown ^ 2) 3 2 q11EdgeS001G022082F03AtanH4 q11EdgeS001G022082F03AtanH3 q11EdgeS001G022082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_992977a49aae5eca : q11EdgeS001G022082F03AtanH2 = N3.frac (193201279808028542961929397333878604978806673909537951037680378579541663) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanH2_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 2 4 = q11EdgeS001G022082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH2 = N3.frac (193201279808028542961929397333878604978806673909537951037680378579541663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_992977a49aae5eca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F03AtanH3 = N3.frac (91319344211222633769880581883561051255526553861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90fe49109780f751
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-104288751783198009225 : Int) * (91319344211222633769880581883561051255526553861 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-9523580421448617248753361975621537964875462246574501374059937367725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH3) = N3.frac (-9523580421448617248753361975621537964875462246574501374059937367725) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-9523580421448617248753361975621537964875462246574501374059937367725 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193201279808028542961929397333878604978806673909537951037680378579541663 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH3)) = N3.frac (193201279808028542961929397333878604978806673909537951037680378579541663) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193201279808028542961929397333878604978806673909537951037680378579541663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193201279808028542961929397333878604978806673909537951037680378579541663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH3)) = q11EdgeS001G022082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F03AtanDown ^ 2) 2 3 q11EdgeS001G022082F03AtanH3 q11EdgeS001G022082F03AtanH2 q11EdgeS001G022082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_132db73800fb7aac : q11EdgeS001G022082F03AtanH1 = N3.frac (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967) (((21 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanH1_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 1 5 = q11EdgeS001G022082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH1 = N3.frac (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_132db73800fb7aac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F03AtanH2 = N3.frac (193201279808028542961929397333878604978806673909537951037680378579541663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_992977a49aae5eca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-104288751783198009225 : Int) * (193201279808028542961929397333878604978806673909537951037680378579541663 : Int) * (((7 * 2 ^ 312 : Nat) : Int) : Int) = (-4029744062819134848643920483578683731151975111942312044582542322312869930414855354909168235 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH2) = N3.frac (-4029744062819134848643920483578683731151975111942312044582542322312869930414855354909168235) (((7 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 312 : Nat) : Int) + (-4029744062819134848643920483578683731151975111942312044582542322312869930414855354909168235 : Int) * 3) * (((21 * 2 ^ 312 : Nat) : Int) : Int) = (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967 : Int) * 3 * ((7 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH2)) = N3.frac (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967) (((21 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967 : Int) * ((21 * 2 ^ 312 : Nat) : Int) = (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967 : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH2)) = q11EdgeS001G022082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F03AtanDown ^ 2) 1 4 q11EdgeS001G022082F03AtanH2 q11EdgeS001G022082F03AtanH1 q11EdgeS001G022082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e73701b4e7be831d : q11EdgeS001G022082F03AtanH0 = N3.frac (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043) (((7 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanH0_exact : hsum (-q11EdgeS001G022082F03AtanDown ^ 2) 0 6 = q11EdgeS001G022082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge8 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (-104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F03AtanH0 = N3.frac (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e73701b4e7be831d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F03AtanH1 = N3.frac (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_132db73800fb7aac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-104288751783198009225 : Int) * (58393806281273927660942943016622954582474245857853897242105671336921882017023145473625642059967 : Int) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (-2029939056314641811729377183471651309422559900537975638188639908222987632761355604869525582566066045165194156398525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH1) = N3.frac (-2029939056314641811729377183471651309422559900537975638188639908222987632761355604869525582566066045165194156398525) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 390 : Nat) : Int) + (-2029939056314641811729377183471651309422559900537975638188639908222987632761355604869525582566066045165194156398525 : Int) * 1) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043 : Int) * 1 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH1)) = N3.frac (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) = (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F03AtanDown ^ 2)) * q11EdgeS001G022082F03AtanH1)) = q11EdgeS001G022082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F03AtanDown ^ 2) 0 5 q11EdgeS001G022082F03AtanH1 q11EdgeS001G022082F03AtanH0 q11EdgeS001G022082F03AtanH1_exact hBridge33
theorem q11EdgeS001G022082F03AtanP0_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8c61ff66c8504955 : q11EdgeS001G022082F03AtanP1 = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanP1_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP1 = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c61ff66c8504955
  have hBridge2 : q11EdgeS001G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge10 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104288751783198009225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03AtanP0 * (q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104288751783198009225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (104288751783198009225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F03AtanP0 * (q11EdgeS001G022082F03AtanDown ^ 2)) = q11EdgeS001G022082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03AtanDown ^ 2) 0 q11EdgeS001G022082F03AtanP0 q11EdgeS001G022082F03AtanP1 q11EdgeS001G022082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_753a9ed84982f958 : q11EdgeS001G022082F03AtanP2 = N3.frac (10876143748497485948922577604003185100625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanP2_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP2 = N3.frac (10876143748497485948922577604003185100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_753a9ed84982f958
  have hBridge2 : q11EdgeS001G022082F03AtanP1 = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c61ff66c8504955
  have hBridge3 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge10 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104288751783198009225 : Int) * (104288751783198009225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10876143748497485948922577604003185100625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03AtanP1 * (q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (10876143748497485948922577604003185100625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10876143748497485948922577604003185100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10876143748497485948922577604003185100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F03AtanP1 * (q11EdgeS001G022082F03AtanDown ^ 2)) = q11EdgeS001G022082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03AtanDown ^ 2) 1 q11EdgeS001G022082F03AtanP1 q11EdgeS001G022082F03AtanP2 q11EdgeS001G022082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b743f3b5d18cbdb9 : q11EdgeS001G022082F03AtanP3 = N3.frac (1134259455745435068121345494135637587276855530743681303265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanP3_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP3 = N3.frac (1134259455745435068121345494135637587276855530743681303265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b743f3b5d18cbdb9
  have hBridge2 : q11EdgeS001G022082F03AtanP2 = N3.frac (10876143748497485948922577604003185100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_753a9ed84982f958
  have hBridge3 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge10 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10876143748497485948922577604003185100625 : Int) * (104288751783198009225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1134259455745435068121345494135637587276855530743681303265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03AtanP2 * (q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (1134259455745435068121345494135637587276855530743681303265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1134259455745435068121345494135637587276855530743681303265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1134259455745435068121345494135637587276855530743681303265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F03AtanP2 * (q11EdgeS001G022082F03AtanDown ^ 2)) = q11EdgeS001G022082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03AtanDown ^ 2) 2 q11EdgeS001G022082F03AtanP2 q11EdgeS001G022082F03AtanP3 q11EdgeS001G022082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_135eb65f39978ed9 : q11EdgeS001G022082F03AtanP4 = N3.frac (118290502837980944890431771757023520301212024990016064856006232949865991375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanP4_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP4 = N3.frac (118290502837980944890431771757023520301212024990016064856006232949865991375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_135eb65f39978ed9
  have hBridge2 : q11EdgeS001G022082F03AtanP3 = N3.frac (1134259455745435068121345494135637587276855530743681303265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b743f3b5d18cbdb9
  have hBridge3 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge10 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1134259455745435068121345494135637587276855530743681303265625 : Int) * (104288751783198009225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (118290502837980944890431771757023520301212024990016064856006232949865991375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03AtanP3 * (q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (118290502837980944890431771757023520301212024990016064856006232949865991375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118290502837980944890431771757023520301212024990016064856006232949865991375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (118290502837980944890431771757023520301212024990016064856006232949865991375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F03AtanP3 * (q11EdgeS001G022082F03AtanDown ^ 2)) = q11EdgeS001G022082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03AtanDown ^ 2) 3 q11EdgeS001G022082F03AtanP3 q11EdgeS001G022082F03AtanP4 q11EdgeS001G022082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b892d959b83eb6ce : q11EdgeS001G022082F03AtanP5 = N3.frac (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanP5_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP5 = N3.frac (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b892d959b83eb6ce
  have hBridge2 : q11EdgeS001G022082F03AtanP4 = N3.frac (118290502837980944890431771757023520301212024990016064856006232949865991375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_135eb65f39978ed9
  have hBridge3 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge10 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118290502837980944890431771757023520301212024990016064856006232949865991375390625 : Int) * (104288751783198009225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03AtanP4 * (q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F03AtanP4 * (q11EdgeS001G022082F03AtanDown ^ 2)) = q11EdgeS001G022082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03AtanDown ^ 2) 4 q11EdgeS001G022082F03AtanP4 q11EdgeS001G022082F03AtanP5 q11EdgeS001G022082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2061733289be090b : q11EdgeS001G022082F03AtanP6 = N3.frac (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanP6_exact : (q11EdgeS001G022082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G022082F03AtanP6 = N3.frac (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2061733289be090b
  have hBridge2 : q11EdgeS001G022082F03AtanP5 = N3.frac (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b892d959b83eb6ce
  have hBridge3 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10212186435 : Int) * (10212186435 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104288751783198009225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F03AtanDown ^ 2) = (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanDown) := pow_two q11EdgeS001G022082F03AtanDown
  have hBridge10 : (q11EdgeS001G022082F03AtanDown ^ 2) = N3.frac (104288751783198009225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12336368888779874437353850083927657800626947383800193200579417378549137788442904094096332156728515625 : Int) * (104288751783198009225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F03AtanP5 * (q11EdgeS001G022082F03AtanDown ^ 2)) = N3.frac (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F03AtanP5 * (q11EdgeS001G022082F03AtanDown ^ 2)) = q11EdgeS001G022082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F03AtanDown ^ 2) 5 q11EdgeS001G022082F03AtanP5 q11EdgeS001G022082F03AtanP6 q11EdgeS001G022082F03AtanP5_exact hBridge19
def q11EdgeS001G022082F03AtanSeries : QI := ⟨((708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Rat) / (91 * 2 ^ 507)), ((708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS001G022082F03AtanShifted : QI := ⟨((708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Rat) / (91 * 2 ^ 507)), ((708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS001G022082F03AtanPositive : QI := ⟨((5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179 : Rat) / (8678436279296875 * 2 ^ 507)), ((5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS001G022082F03AtanValue : QI := ⟨((853343401025 : Rat) / 549755813888), ((426671700513 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a8473f2d71828a05 : q11EdgeS001G022082F03AtanSeries.lo = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bfc77f1143c792b : q11EdgeS001G022082F03AtanSeries.hi = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanSeries_exact : atser q11EdgeS001G022082F03AtanRatio = q11EdgeS001G022082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082F03AtanRatio q11EdgeS001G022082F03AtanDown q11EdgeS001G022082F03AtanUp q11EdgeS001G022082F03AtanH0 q11EdgeS001G022082F03AtanP6 q11EdgeS001G022082F03AtanSeries
    q11EdgeS001G022082F03AtanDown_exact q11EdgeS001G022082F03AtanUp_exact q11EdgeS001G022082F03AtanH0_exact q11EdgeS001G022082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03AtanDown = N3.frac (10212186435) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082F03AtanUp = N3.frac (20424372871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082F03AtanH0 = N3.frac (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e73701b4e7be831d
  have hBridge7 : q11EdgeS001G022082F03AtanP6 = N3.frac (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2061733289be090b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10212186435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10212186435 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (10212186435 : Int) * (17650068836928412045289280587680867333366300633267982131602646805193860365997988998308721756605876141036204145501055043 : Int) * (((7 * 2 ^ 429 : Nat) : Int) : Int) = (180245793553296556554993796868423381490837958213191196844174934514096828374928798485807566264999899968780070818576640588312941705 : Int) * 549755813888 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanH0) = N3.frac (180245793553296556554993796868423381490837958213191196844174934514096828374928798485807566264999899968780070818576640588312941705) (((7 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10212186435 : Int) * (1286544512947930573766083868875062969004032117967306930328253244580764579473665637534794653380202561139358501289306640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) = N3.frac (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) / (13 : Rat)) = N3.frac (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((180245793553296556554993796868423381490837958213191196844174934514096828374928798485807566264999899968780070818576640588312941705 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanH0) - ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) / (13 : Rat))) = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((180245793553296556554993796868423381490837958213191196844174934514096828374928798485807566264999899968780070818576640588312941705 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13138432423150538466735768548798236761833802255410051607379677881552421300429447663358456799759831492419615031468587285946044921875 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (708187329536401920136998409271348596033801473897052117649050803796233713385997563758098248388940016945581546233183149886823872352347233907428662486730885 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanH0) + ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) / (13 : Rat))) = N3.frac (708187329536401920136998409271348596033801473897052117649050803796233713385997563758098248388940016945581546233183149886823872352347233907428662486730885) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20424372871 : Int) * 549755813888 - (10212186435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082F03AtanUp - q11EdgeS001G022082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((708187329536401920136998409271348596033801473897052117649050803796233713385997563758098248388940016945581546233183149886823872352347233907428662486730885 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 507 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * ((91 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanH0) + ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F03AtanUp - q11EdgeS001G022082F03AtanDown)) = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082F03AtanSeries.lo = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8473f2d71828a05
  have hBridge52 : q11EdgeS001G022082F03AtanSeries.hi = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bfc77f1143c792b
  have hInt53 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanH0) - ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) / (13 : Rat))) = q11EdgeS001G022082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanH0) + ((q11EdgeS001G022082F03AtanDown * q11EdgeS001G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F03AtanUp - q11EdgeS001G022082F03AtanDown)) = q11EdgeS001G022082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e2f8753be9071926 : q11EdgeS001G022082F03AtanShifted.lo = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7421317978b71150 : q11EdgeS001G022082F03AtanShifted.hi = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanShifted_exact : atanS q11EdgeS001G022082F03AtanReduced = q11EdgeS001G022082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082F03AtanReduced q11EdgeS001G022082F03AtanRatio q11EdgeS001G022082F03AtanIndex q11EdgeS001G022082F03AtanSeries q11EdgeS001G022082F03AtanShifted
    q11EdgeS001G022082F03AtanIndex_exact q11EdgeS001G022082F03AtanRatio_exact q11EdgeS001G022082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03AtanSeries.lo = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8473f2d71828a05
  have hBridge5 : q11EdgeS001G022082F03AtanSeries.hi = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bfc77f1143c792b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * 1) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * 1 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082F03AtanSeries.lo) = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * 1) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * 1 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082F03AtanSeries.hi) = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082F03AtanShifted.lo = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2f8753be9071926
  have hBridge17 : q11EdgeS001G022082F03AtanShifted.hi = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7421317978b71150
  have hInt18 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082F03AtanSeries.lo) = q11EdgeS001G022082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082F03AtanSeries.hi) = q11EdgeS001G022082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fff7ac7dfedf350d : q11EdgeS001G022082F03AtanPositive.lo = N3.frac (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1d884b8f224a74c : q11EdgeS001G022082F03AtanPositive.hi = N3.frac (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F03AtanPositive_exact : atanP q11EdgeS001G022082F03AtanMagnitude = q11EdgeS001G022082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082F03AtanMagnitude q11EdgeS001G022082F03AtanReduced q11EdgeS001G022082F03AtanShifted q11EdgeS001G022082F03AtanPositive
    q11EdgeS001G022082F03AtanReduced_exact q11EdgeS001G022082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03AtanMagnitude = N3.frac (1848159208910803142181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (1848159208910803142181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813828064198303142180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082F03AtanShifted.lo = N3.frac (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2f8753be9071926
  have hBridge24 : q11EdgeS001G022082F03AtanShifted.hi = N3.frac (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7421317978b71150
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 507 : Nat) : Int) - (708187329571079546855596467505690069167490210936007492524845771414420149338867293766960390897600643822873754408908766431263325804921179926327006476339333 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179 : Int) * 100000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F03AtanShifted.hi) = N3.frac (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 507 : Nat) : Int) - (708187329536401920136814471217424488495267173137368942334385130564657972663494248267756514490734004678294527837986512245929997741906673685425417857824635 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453 : Int) * 200000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F03AtanShifted.lo) = N3.frac (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082F03AtanPositive.lo = N3.frac (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fff7ac7dfedf350d
  have hBridge46 : q11EdgeS001G022082F03AtanPositive.hi = N3.frac (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1d884b8f224a74c
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F03AtanShifted.hi) = q11EdgeS001G022082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F03AtanShifted.lo) = q11EdgeS001G022082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082F03AtanValue_exact : atanI q11EdgeS001G022082F03AtanArgument = q11EdgeS001G022082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082F03AtanArgument q11EdgeS001G022082F03AtanMagnitude q11EdgeS001G022082F03AtanPositive q11EdgeS001G022082F03AtanValue
    q11EdgeS001G022082F03AtanMagnitude_exact q11EdgeS001G022082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03AtanArgument = N3.frac (1848159208910803142181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (1848159208910803142181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848159208910803142181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F03AtanPositive.lo = N3.frac (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fff7ac7dfedf350d
  have hBridge10 : q11EdgeS001G022082F03AtanPositive.hi = N3.frac (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1d884b8f224a74c
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1706686802050 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 659403341775818143127014599936198823402735785353845115111199419246923447252297794603017481653249024684476024613385896508275087786618341643298316351830159012133972475904 rfl
  have hInt13 : (5644211563783077605020519139502244706709074992829051602545952598743402497153557441195934993004373779915438532365903396117396894033994789905270848115639572657702801879179 : Int) * 1099511627776 < ((1706686802050 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2976809369632249607986269853326881289533231331222313281409546607324709554124965199713115067195106423322490384756828537840342714284616653081468480652969840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS001G022082F03AtanPositive.lo) = N3.frac (1706686802050) 1099511627776 := root129_rdn_cert (1706686802050 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1706686802052 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 659403361785396232310502588596108245666307357917528006575781161787564694760656941061518657352417958366802639801066301631999433925444994698473183134045729395861018902527 rfl
  have hInt17 : (5644211563786384721234262756111068185711244716887381940529614047566502612931038514077359201522351960344990694226177035061813032544374924943310856816939913624063452270453 : Int) * 1099511627776 ≤ (1706686802052 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2976809349622671518802781864666971867269659758658630389944964864784068306616606053254613891495937489640163769569148132716618368145790000026293613870754270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS001G022082F03AtanPositive.hi) = N3.frac (1706686802052) 1099511627776 := root129_rup_cert (1706686802052 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082F03AtanValue.lo = N3.frac (853343401025) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G022082F03AtanValue.hi = N3.frac (426671700513) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706686802050 : Int) * 549755813888 = (853343401025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082F03AtanPositive.lo) = q11EdgeS001G022082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706686802052 : Int) * 274877906944 = (426671700513 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082F03AtanPositive.hi) = q11EdgeS001G022082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082F03 : EV := ⟨⟨((2608212992555 : Rat) / 549755813888), ((5216425985117 : Rat) / 1099511627776)⟩, ⟨((1951869100953 : Rat) / 1099511627776), ((975934550477 : Rat) / 549755813888)⟩, ⟨((853343401025 : Rat) / 549755813888), ((426671700513 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G022082F03AtU_exact : edge q11EdgeS001G022082F03U q11EdgeS001G022082Y = q11EdgeS001G022082F03 := by
  refine q11Edge082_exact q11EdgeS001G022082F03U q11EdgeS001G022082Y q11EdgeS001G022082F03LogArgument q11EdgeS001G022082F03AtanArgument q11EdgeS001G022082F03LogValue q11EdgeS001G022082F03AtanValue q11EdgeS001G022082F03
    q11EdgeS001G022082F03LogArgument_exact q11EdgeS001G022082F03AtanArgument_exact q11EdgeS001G022082F03LogValue_exact q11EdgeS001G022082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F03U = N3.frac (1848159208910803142181) (313219209776942845000) := rfl
  have hBridge5 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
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
  have hInt17 : 0 < (313219209776942845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313219209776942844999 rfl
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (1848159208910803142181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848159208910803142181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082F03LogValue.lo = N3.frac (1951869100953) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G022082F03LogValue.hi = N3.frac (975934550477) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1951869100953 : Int) * (1099511627776 : Int) = (1951869100953 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) = N3.frac (1951869100953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (975934550477 : Int) * (549755813888 : Int) = (975934550477 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) = N3.frac (975934550477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082F03AtanValue.lo = N3.frac (853343401025) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G022082F03AtanValue.hi = N3.frac (426671700513) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1951869100953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852357473177 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) - (1 : Rat)) = N3.frac (852357473177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1848159208910803142181 : Int) * (852357473177 : Int) * (344388163192558841378866462720000 : Int) = (1575292313336015428647069024779037 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) - (1 : Rat))) = N3.frac (1575292313336015428647069024779037) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (853343401025 : Int) * (1076213009976746379308957696 : Int) = (183101598687788723939453125 : Int) * 62643841955388569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.lo) = N3.frac (183101598687788723939453125) (1076213009976746379308957696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1575292313336015428647069024779037 : Int) * 1076213009976746379308957696 + (183101598687788723939453125 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (1633884824916107820307694024779037 : Int) * 344388163192558841378866462720000 * 1076213009976746379308957696 := rfl
  have hBridge57 : ((q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.lo)) = N3.frac (1633884824916107820307694024779037) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((975934550477 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426178736589 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) - (1 : Rat)) = N3.frac (426178736589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1848159208910803142181 : Int) * (426178736589 : Int) * (172194081596279420689433231360000 : Int) = (787646156668931793927989913960609 : Int) * 313219209776942845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) - (1 : Rat))) = N3.frac (787646156668931793927989913960609) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538106504988373189654478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (426671700513 : Int) * (538106504988373189654478848 : Int) = (91550799344001646796953125 : Int) * 62643841955388569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.hi) = N3.frac (91550799344001646796953125) (538106504988373189654478848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538106504988373189654478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((787646156668931793927989913960609 : Int) * 538106504988373189654478848 + (91550799344001646796953125 : Int) * 172194081596279420689433231360000) * (172194081596279420689433231360000 : Int) = (816942412459012320903014913960609 : Int) * 172194081596279420689433231360000 * 538106504988373189654478848 := rfl
  have hBridge77 : ((q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.hi)) = N3.frac (816942412459012320903014913960609) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5216425985110 : Int) * 344388163192558841378866462720000 ≤ (1633884824916107820307694024779037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47275387442247832430760492531712 rfl
  have hInt80 : (1633884824916107820307694024779037 : Int) * 1099511627776 < ((5216425985110 : Int)+1) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297112775750311008948105970188287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.lo))) = N3.frac (5216425985110) 1099511627776 := root129_rdn_cert (5216425985110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172194081596279420689433231360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5216425985117 : Int)-1) * 172194081596279420689433231360000 < (816942412459012320903014913960609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44256967039062486038644296515583 rfl
  have hInt84 : (816942412459012320903014913960609 : Int) * 1099511627776 ≤ (5216425985117 : Int) * 172194081596279420689433231360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127937114557216934650788934844416 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.hi))) = N3.frac (5216425985117) 1099511627776 := root129_rup_cert (5216425985117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082F03.g.lo = N3.frac (2608212992555) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5216425985110 : Int) * 549755813888 = (2608212992555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.lo))) = q11EdgeS001G022082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082F03.g.hi = N3.frac (5216425985117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5216425985117 : Int) * 1099511627776 = (5216425985117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F03AtanValue.hi))) = q11EdgeS001G022082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082F03.l.lo = N3.frac (1951869100953) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1951869100953 : Int) * 1099511627776 = (1951869100953 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.lo) = q11EdgeS001G022082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082F03.l.hi = N3.frac (975934550477) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (975934550477 : Int) * 549755813888 = (975934550477 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F03LogValue.hi) = q11EdgeS001G022082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082F03.a.lo = N3.frac (853343401025) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853343401025 : Int) * 549755813888 = (853343401025 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G022082F03AtanValue.lo = q11EdgeS001G022082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082F03.a.hi = N3.frac (426671700513) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426671700513 : Int) * 274877906944 = (426671700513 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G022082F03AtanValue.hi = q11EdgeS001G022082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082F03_exact : edge (q11EdgeS001G022082X + frequencyEdge 3) q11EdgeS001G022082Y = q11EdgeS001G022082F03 := by
  rw [q11EdgeS001G022082F03U_exact]
  exact q11EdgeS001G022082F03AtU_exact

end Li2Lean.P0.Q11Data
end
