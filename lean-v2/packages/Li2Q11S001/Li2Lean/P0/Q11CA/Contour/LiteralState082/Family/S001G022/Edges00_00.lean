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
def q11EdgeS001G022082P00U : Rat := ((673587172247267473431 : Rat) / 313219209776942845000)
def q11EdgeS001G022082P00LogArgument : Rat := ((454898306113340597080742307680950290911761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082P00AtanArgument : Rat := ((673587172247267473431 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082P00U_exact : q11EdgeS001G022082X - pinnedEdge 0 = q11EdgeS001G022082P00U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (8 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (673587172247267473431 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 0) = N3.frac (673587172247267473431) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P00U = N3.frac (673587172247267473431) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673587172247267473431 : Int) * 313219209776942845000 = (673587172247267473431 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 0) = q11EdgeS001G022082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P00LogArgument_exact : q11EdgeS001G022082P00U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P00LogArgument := by
  have hBridge1 : q11EdgeS001G022082P00U = N3.frac (673587172247267473431) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673587172247267473431 : Int) * (673587172247267473431 : Int) * (98106273373292528301859394396694025000000 : Int) = (453719678616069980373086057680950290911761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082P00U * q11EdgeS001G022082P00U) = N3.frac (453719678616069980373086057680950290911761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00U ^ 2) = (q11EdgeS001G022082P00U * q11EdgeS001G022082P00U) := pow_two q11EdgeS001G022082P00U
  have hBridge8 : (q11EdgeS001G022082P00U ^ 2) = N3.frac (453719678616069980373086057680950290911761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453719678616069980373086057680950290911761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (454898306113340597080742307680950290911761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P00U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (454898306113340597080742307680950290911761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P00LogArgument = N3.frac (454898306113340597080742307680950290911761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454898306113340597080742307680950290911761 : Int) * 98106273373292528301859394396694025000000 = (454898306113340597080742307680950290911761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P00U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P00AtanArgument_exact : q11EdgeS001G022082P00U / q11EdgeS001G022082Y = q11EdgeS001G022082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P00U = N3.frac (673587172247267473431) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673587172247267473431 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (673587172247267473431 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P00U / q11EdgeS001G022082Y) = N3.frac (673587172247267473431) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P00AtanArgument = N3.frac (673587172247267473431) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673587172247267473431 : Int) * 34331144712500000000 = (673587172247267473431 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P00U / q11EdgeS001G022082Y) = q11EdgeS001G022082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P00LogK : Int := 2
def q11EdgeS001G022082P00LogDown : Rat := ((1274551462993 : Rat) / 1099511627776)
def q11EdgeS001G022082P00LogUp : Rat := ((637275731497 : Rat) / 549755813888)
def q11EdgeS001G022082P00LogY : Rat := ((175039835217 : Rat) / 2374063090769)
theorem q11EdgeS001G022082P00LogK_exact : logRed q11EdgeS001G022082P00LogArgument = q11EdgeS001G022082P00LogK := by
  have hBridge1 : q11EdgeS001G022082P00LogArgument = N3.frac (454898306113340597080742307680950290911761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (24879036829460840568486757937489834769841 : Int) * 454898306113340597080742307680950290911761 + (-115358899306984549016164287798200912045499 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P00LogArgument.num = (454898306113340597080742307680950290911761 : Int) ∧ q11EdgeS001G022082P00LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (24879036829460840568486757937489834769841) (-115358899306984549016164287798200912045499) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454898306113340597080742307680950290911761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454898306113340597080742307680950290911761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454898306113340597080742307680950290911761 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454898306113340597080742307680950290911761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (454898306113340597080742307680950290911761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P00LogArgument / pow2z (2 : Int)) = N3.frac (454898306113340597080742307680950290911761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (392425093493170113207437577586776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392425093493170113207437577586776099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454898306113340597080742307680950290911761 : Int) * 3 ≤ (4 : Int) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205005455632658661587523387304253527264717 rfl
  have hBridge42 : (q11EdgeS001G022082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392425093493170113207437577586776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392425093493170113207437577586776099999999 rfl
  have hInt45 : (2 : Int) * 392425093493170113207437577586776100000000 ≤ (454898306113340597080742307680950290911761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579844731353681564827351767869298672735283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454898306113340597080742307680950290911761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G022082P00LogDown_exact : rdn (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK) = q11EdgeS001G022082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogArgument = N3.frac (454898306113340597080742307680950290911761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454898306113340597080742307680950290911761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (454898306113340597080742307680950290911761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK) = N3.frac (454898306113340597080742307680950290911761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392425093493170113207437577586776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274551462993 : Int) * 392425093493170113207437577586776100000000 ≤ (454898306113340597080742307680950290911761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339479203387732218722857361604208992673536 rfl
  have hInt18 : (454898306113340597080742307680950290911761 : Int) * 1099511627776 < ((1274551462993 : Int)+1) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52945890105437894484580215982567107326463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK)) = N3.frac (1274551462993) 1099511627776 := root129_rdn_cert (1274551462993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P00LogDown = N3.frac (1274551462993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274551462993 : Int) * 1099511627776 = (1274551462993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK)) = q11EdgeS001G022082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P00LogUp_exact : rup (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK) = q11EdgeS001G022082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogArgument = N3.frac (454898306113340597080742307680950290911761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454898306113340597080742307680950290911761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (454898306113340597080742307680950290911761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK) = N3.frac (454898306113340597080742307680950290911761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392425093493170113207437577586776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274551462994 : Int)-1) * 392425093493170113207437577586776100000000 < (454898306113340597080742307680950290911761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339479203387732218722857361604208992673535 rfl
  have hInt18 : (454898306113340597080742307680950290911761 : Int) * 1099511627776 ≤ (1274551462994 : Int) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52945890105437894484580215982567107326464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK)) = N3.frac (1274551462994) 1099511627776 := root129_rup_cert (1274551462994 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P00LogUp = N3.frac (637275731497) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274551462994 : Int) * 549755813888 = (637275731497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P00LogArgument / pow2z q11EdgeS001G022082P00LogK)) = q11EdgeS001G022082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P00LogY_exact : logCoordinate q11EdgeS001G022082P00LogDown = q11EdgeS001G022082P00LogY := by
  have hBridge1 : q11EdgeS001G022082P00LogDown = N3.frac (1274551462993) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274551462993 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (175039835217 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P00LogDown - (1 : Rat)) = N3.frac (175039835217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274551462993 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2374063090769 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P00LogDown + (1 : Rat)) = N3.frac (2374063090769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175039835217 : Int) * 1099511627776 * (2374063090769 : Int) = (175039835217 : Int) * 1099511627776 * (2374063090769 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P00LogDown - (1 : Rat)) / (q11EdgeS001G022082P00LogDown + (1 : Rat))) = N3.frac (175039835217) (2374063090769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P00LogDown = ((q11EdgeS001G022082P00LogDown - (1 : Rat)) / (q11EdgeS001G022082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P00LogDown = N3.frac (175039835217) (2374063090769) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt23 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175039835217 : Int) * 2374063090769 = (175039835217 : Int) * 2374063090769 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P00LogDown = q11EdgeS001G022082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P00LogH0 : Rat := ((2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892 : Rat) / 2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385)
def q11EdgeS001G022082P00LogH1 : Rat := ((389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489 : Rat) / 1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355)
def q11EdgeS001G022082P00LogH2 : Rat := ((13839948438702088128072193025030798889633745578784006120676087511183497148512 : Rat) / 68930950396761910807023477065344504837315436152406181617717432715185810969185)
def q11EdgeS001G022082P00LogH3 : Rat := ((350915224119438522266567689084019975368485639591415 : Rat) / 2446018569711949902689683271903701501662963940568717)
def q11EdgeS001G022082P00LogH4 : Rat := ((62273681643683379084058772 : Rat) / 557981380336214056168124739)
def q11EdgeS001G022082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P00LogP1 : Rat := ((30638943912794513437089 : Rat) / 5636175558951657133011361)
def q11EdgeS001G022082P00LogP2 : Rat := ((938744884091367969017231674706050976360793921 : Rat) / 31766474931324024710255626907840279242376155072321)
def q11EdgeS001G022082P00LogP3 : Rat := ((28762151852098209710481462724608246951069706966284017619118527135969 : Rat) / 179041429601978989109151888481414298278741392603652419786279046013469638881)
def q11EdgeS001G022082P00LogP4 : Rat := ((881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241 : Rat) / 1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041)
def q11EdgeS001G022082P00LogP5 : Rat := ((27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449 : Rat) / 5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801)
def q11EdgeS001G022082P00LogP6 : Rat := ((827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961 : Rat) / 32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161)
theorem q11EdgeS001G022082P00LogH6_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 6 0 = q11EdgeS001G022082P00LogH6 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P00LogH5_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 5 1 = q11EdgeS001G022082P00LogH5 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638943912794513437089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5636175558951657133011361 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH6)) = q11EdgeS001G022082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 5 0 q11EdgeS001G022082P00LogH6 q11EdgeS001G022082P00LogH5 q11EdgeS001G022082P00LogH6_exact hBridge32
theorem q11EdgeS001G022082P00LogH4_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 4 2 = q11EdgeS001G022082P00LogH4 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH4 = N3.frac (62273681643683379084058772) (557981380336214056168124739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61997931148468228463124971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638943912794513437089 : Int) * (1 : Int) * (61997931148468228463124971 : Int) = (30638943912794513437089 : Int) * 5636175558951657133011361 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH5) = N3.frac (30638943912794513437089) (61997931148468228463124971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61997931148468228463124971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557981380336214056168124739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61997931148468228463124971 + (30638943912794513437089 : Int) * 9) * (557981380336214056168124739 : Int) = (62273681643683379084058772 : Int) * 9 * 61997931148468228463124971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH5)) = N3.frac (62273681643683379084058772) (557981380336214056168124739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557981380336214056168124739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557981380336214056168124739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62273681643683379084058772 : Int) * 557981380336214056168124739 = (62273681643683379084058772 : Int) * 557981380336214056168124739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH5)) = q11EdgeS001G022082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 4 1 q11EdgeS001G022082P00LogH5 q11EdgeS001G022082P00LogH4 q11EdgeS001G022082P00LogH5_exact hBridge32
theorem q11EdgeS001G022082P00LogH3_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 3 3 = q11EdgeS001G022082P00LogH3 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH3 = N3.frac (350915224119438522266567689084019975368485639591415) (2446018569711949902689683271903701501662963940568717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P00LogH4 = N3.frac (62273681643683379084058772) (557981380336214056168124739) := rfl
  have hInt19 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557981380336214056168124739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349431224244564271812811895986243071666137705795531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638943912794513437089 : Int) * (62273681643683379084058772 : Int) * (349431224244564271812811895986243071666137705795531 : Int) = (211999982124892921965113299682414814621133399412 : Int) * 5636175558951657133011361 * 557981380336214056168124739 := rfl
  have hBridge23 : ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH4) = N3.frac (211999982124892921965113299682414814621133399412) (349431224244564271812811895986243071666137705795531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349431224244564271812811895986243071666137705795531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2446018569711949902689683271903701501662963940568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349431224244564271812811895986243071666137705795531 + (211999982124892921965113299682414814621133399412 : Int) * 7) * (2446018569711949902689683271903701501662963940568717 : Int) = (350915224119438522266567689084019975368485639591415 : Int) * 7 * 349431224244564271812811895986243071666137705795531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH4)) = N3.frac (350915224119438522266567689084019975368485639591415) (2446018569711949902689683271903701501662963940568717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2446018569711949902689683271903701501662963940568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2446018569711949902689683271903701501662963940568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350915224119438522266567689084019975368485639591415 : Int) * 2446018569711949902689683271903701501662963940568717 = (350915224119438522266567689084019975368485639591415 : Int) * 2446018569711949902689683271903701501662963940568717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH4)) = q11EdgeS001G022082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 3 2 q11EdgeS001G022082P00LogH4 q11EdgeS001G022082P00LogH3 q11EdgeS001G022082P00LogH4_exact hBridge32
theorem q11EdgeS001G022082P00LogH2_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 2 4 = q11EdgeS001G022082P00LogH2 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH2 = N3.frac (13839948438702088128072193025030798889633745578784006120676087511183497148512) (68930950396761910807023477065344504837315436152406181617717432715185810969185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P00LogH3 = N3.frac (350915224119438522266567689084019975368485639591415) (2446018569711949902689683271903701501662963940568717) := rfl
  have hInt19 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2446018569711949902689683271903701501662963940568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13786190079352382161404695413068900967463087230481236323543486543037162193837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638943912794513437089 : Int) * (350915224119438522266567689084019975368485639591415 : Int) * (13786190079352382161404695413068900967463087230481236323543486543037162193837 : Int) = (10751671869941193333499522392379584434131669660553959426520193629266990935 : Int) * 5636175558951657133011361 * 2446018569711949902689683271903701501662963940568717 := rfl
  have hBridge23 : ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH3) = N3.frac (10751671869941193333499522392379584434131669660553959426520193629266990935) (13786190079352382161404695413068900967463087230481236323543486543037162193837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13786190079352382161404695413068900967463087230481236323543486543037162193837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68930950396761910807023477065344504837315436152406181617717432715185810969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13786190079352382161404695413068900967463087230481236323543486543037162193837 + (10751671869941193333499522392379584434131669660553959426520193629266990935 : Int) * 5) * (68930950396761910807023477065344504837315436152406181617717432715185810969185 : Int) = (13839948438702088128072193025030798889633745578784006120676087511183497148512 : Int) * 5 * 13786190079352382161404695413068900967463087230481236323543486543037162193837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH3)) = N3.frac (13839948438702088128072193025030798889633745578784006120676087511183497148512) (68930950396761910807023477065344504837315436152406181617717432715185810969185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68930950396761910807023477065344504837315436152406181617717432715185810969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68930950396761910807023477065344504837315436152406181617717432715185810969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13839948438702088128072193025030798889633745578784006120676087511183497148512 : Int) * 68930950396761910807023477065344504837315436152406181617717432715185810969185 = (13839948438702088128072193025030798889633745578784006120676087511183497148512 : Int) * 68930950396761910807023477065344504837315436152406181617717432715185810969185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH3)) = q11EdgeS001G022082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 2 3 q11EdgeS001G022082P00LogH3 q11EdgeS001G022082P00LogH2 q11EdgeS001G022082P00LogH3_exact hBridge32
theorem q11EdgeS001G022082P00LogH1_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 1 5 = q11EdgeS001G022082P00LogH1 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH1 = N3.frac (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489) (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P00LogH2 = N3.frac (13839948438702088128072193025030798889633745578784006120676087511183497148512) (68930950396761910807023477065344504837315436152406181617717432715185810969185) := rfl
  have hInt19 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68930950396761910807023477065344504837315436152406181617717432715185810969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388506937881538514666252553217539557530065626432024902026788052539761603864141810362521774445025910785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638943912794513437089 : Int) * (13839948438702088128072193025030798889633745578784006120676087511183497148512 : Int) * (388506937881538514666252553217539557530065626432024902026788052539761603864141810362521774445025910785 : Int) = (424041403969361273236452730049512279359883281246727572666219987114834013470234450304583299801961568 : Int) * 5636175558951657133011361 * 68930950396761910807023477065344504837315436152406181617717432715185810969185 := rfl
  have hBridge23 : ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH2) = N3.frac (424041403969361273236452730049512279359883281246727572666219987114834013470234450304583299801961568) (388506937881538514666252553217539557530065626432024902026788052539761603864141810362521774445025910785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388506937881538514666252553217539557530065626432024902026788052539761603864141810362521774445025910785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 388506937881538514666252553217539557530065626432024902026788052539761603864141810362521774445025910785 + (424041403969361273236452730049512279359883281246727572666219987114834013470234450304583299801961568 : Int) * 3) * (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 : Int) = (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489 : Int) * 3 * 388506937881538514666252553217539557530065626432024902026788052539761603864141810362521774445025910785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH2)) = N3.frac (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489) (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489 : Int) * 1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 = (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489 : Int) * 1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH2)) = q11EdgeS001G022082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 1 4 q11EdgeS001G022082P00LogH2 q11EdgeS001G022082P00LogH1 q11EdgeS001G022082P00LogH2_exact hBridge32
theorem q11EdgeS001G022082P00LogH0_exact : hsum (q11EdgeS001G022082P00LogY ^ 2) 0 6 = q11EdgeS001G022082P00LogH0 := by
  have hBridge1 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt2 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge6 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge8 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P00LogH0 = N3.frac (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892) (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P00LogH1 = N3.frac (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489) (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355) := rfl
  have hInt19 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638943912794513437089 : Int) * (389779062093446598485961911407688094368145276275765084744786712501106105904552513713435524344431795489 : Int) * (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) = (3980806273954253445369254043884608610228209528492203454517128175199326356031262396347024108753437605580737684093566971830507 : Int) * 5636175558951657133011361 * 1165520813644615543998757659652618672590196879296074706080364157619284811592425431087565323335077732355 := rfl
  have hBridge23 : ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH1) = N3.frac (3980806273954253445369254043884608610228209528492203454517128175199326356031262396347024108753437605580737684093566971830507) (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 + (3980806273954253445369254043884608610228209528492203454517128175199326356031262396347024108753437605580737684093566971830507 : Int) * 1) * (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) = (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892 : Int) * 1 * 2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH1)) = N3.frac (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892) (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892 : Int) * 2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 = (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892 : Int) * 2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P00LogY ^ 2) * q11EdgeS001G022082P00LogH1)) = q11EdgeS001G022082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 0 5 q11EdgeS001G022082P00LogH1 q11EdgeS001G022082P00LogH0 q11EdgeS001G022082P00LogH1_exact hBridge32
theorem q11EdgeS001G022082P00LogP0_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P00LogP0 := by
  have hBridge1 : q11EdgeS001G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P00LogP1_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P00LogP1 := by
  have hBridge1 : q11EdgeS001G022082P00LogP1 = N3.frac (30638943912794513437089) (5636175558951657133011361) := rfl
  have hBridge2 : q11EdgeS001G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt4 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge8 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge10 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30638943912794513437089 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 1 * 5636175558951657133011361 := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogP0 * (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30638943912794513437089 : Int) * 5636175558951657133011361 = (30638943912794513437089 : Int) * 5636175558951657133011361 := rfl
  have hBridge19 : (q11EdgeS001G022082P00LogP0 * (q11EdgeS001G022082P00LogY ^ 2)) = q11EdgeS001G022082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 0 q11EdgeS001G022082P00LogP0 q11EdgeS001G022082P00LogP1 q11EdgeS001G022082P00LogP0_exact hBridge19
theorem q11EdgeS001G022082P00LogP2_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P00LogP2 := by
  have hBridge1 : q11EdgeS001G022082P00LogP2 = N3.frac (938744884091367969017231674706050976360793921) (31766474931324024710255626907840279242376155072321) := rfl
  have hBridge2 : q11EdgeS001G022082P00LogP1 = N3.frac (30638943912794513437089) (5636175558951657133011361) := rfl
  have hBridge3 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt4 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge8 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge10 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge9.trans hBridge8
  have hInt11 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31766474931324024710255626907840279242376155072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30638943912794513437089 : Int) * (30638943912794513437089 : Int) * (31766474931324024710255626907840279242376155072321 : Int) = (938744884091367969017231674706050976360793921 : Int) * 5636175558951657133011361 * 5636175558951657133011361 := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogP1 * (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (938744884091367969017231674706050976360793921) (31766474931324024710255626907840279242376155072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31766474931324024710255626907840279242376155072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31766474931324024710255626907840279242376155072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (938744884091367969017231674706050976360793921 : Int) * 31766474931324024710255626907840279242376155072321 = (938744884091367969017231674706050976360793921 : Int) * 31766474931324024710255626907840279242376155072321 := rfl
  have hBridge19 : (q11EdgeS001G022082P00LogP1 * (q11EdgeS001G022082P00LogY ^ 2)) = q11EdgeS001G022082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 1 q11EdgeS001G022082P00LogP1 q11EdgeS001G022082P00LogP2 q11EdgeS001G022082P00LogP1_exact hBridge19
theorem q11EdgeS001G022082P00LogP3_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P00LogP3 := by
  have hBridge1 : q11EdgeS001G022082P00LogP3 = N3.frac (28762151852098209710481462724608246951069706966284017619118527135969) (179041429601978989109151888481414298278741392603652419786279046013469638881) := rfl
  have hBridge2 : q11EdgeS001G022082P00LogP2 = N3.frac (938744884091367969017231674706050976360793921) (31766474931324024710255626907840279242376155072321) := rfl
  have hBridge3 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt4 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge8 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge10 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge9.trans hBridge8
  have hInt11 : (31766474931324024710255626907840279242376155072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179041429601978989109151888481414298278741392603652419786279046013469638881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (938744884091367969017231674706050976360793921 : Int) * (30638943912794513437089 : Int) * (179041429601978989109151888481414298278741392603652419786279046013469638881 : Int) = (28762151852098209710481462724608246951069706966284017619118527135969 : Int) * 31766474931324024710255626907840279242376155072321 * 5636175558951657133011361 := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogP2 * (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (28762151852098209710481462724608246951069706966284017619118527135969) (179041429601978989109151888481414298278741392603652419786279046013469638881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179041429601978989109151888481414298278741392603652419786279046013469638881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179041429601978989109151888481414298278741392603652419786279046013469638881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28762151852098209710481462724608246951069706966284017619118527135969 : Int) * 179041429601978989109151888481414298278741392603652419786279046013469638881 = (28762151852098209710481462724608246951069706966284017619118527135969 : Int) * 179041429601978989109151888481414298278741392603652419786279046013469638881 := rfl
  have hBridge19 : (q11EdgeS001G022082P00LogP2 * (q11EdgeS001G022082P00LogY ^ 2)) = q11EdgeS001G022082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 2 q11EdgeS001G022082P00LogP2 q11EdgeS001G022082P00LogP3 q11EdgeS001G022082P00LogP2_exact hBridge19
theorem q11EdgeS001G022082P00LogP4_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P00LogP4 := by
  have hBridge1 : q11EdgeS001G022082P00LogP4 = N3.frac (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241) (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041) := rfl
  have hBridge2 : q11EdgeS001G022082P00LogP3 = N3.frac (28762151852098209710481462724608246951069706966284017619118527135969) (179041429601978989109151888481414298278741392603652419786279046013469638881) := rfl
  have hBridge3 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt4 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge8 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge10 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge9.trans hBridge8
  have hInt11 : (179041429601978989109151888481414298278741392603652419786279046013469638881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28762151852098209710481462724608246951069706966284017619118527135969 : Int) * (30638943912794513437089 : Int) * (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 : Int) = (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241 : Int) * 179041429601978989109151888481414298278741392603652419786279046013469638881 * 5636175558951657133011361 := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogP3 * (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241) (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241 : Int) * 1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 = (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241 : Int) * 1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 := rfl
  have hBridge19 : (q11EdgeS001G022082P00LogP3 * (q11EdgeS001G022082P00LogY ^ 2)) = q11EdgeS001G022082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 3 q11EdgeS001G022082P00LogP3 q11EdgeS001G022082P00LogP4 q11EdgeS001G022082P00LogP3_exact hBridge19
theorem q11EdgeS001G022082P00LogP5_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P00LogP5 := by
  have hBridge1 : q11EdgeS001G022082P00LogP5 = N3.frac (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449) (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801) := rfl
  have hBridge2 : q11EdgeS001G022082P00LogP4 = N3.frac (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241) (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041) := rfl
  have hBridge3 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt4 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge8 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge10 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge9.trans hBridge8
  have hInt11 : (1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881241957407715882961141590708448923044818493088380988581202693675737884244006045430554241 : Int) * (30638943912794513437089 : Int) * (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 : Int) = (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449 : Int) * 1009108929562437700431824813552050798779391237485778966303345591012367802244524182759796816740327041 * 5636175558951657133011361 := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogP4 * (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449) (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449 : Int) * 5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 = (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449 : Int) * 5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 := rfl
  have hBridge19 : (q11EdgeS001G022082P00LogP4 * (q11EdgeS001G022082P00LogY ^ 2)) = q11EdgeS001G022082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 4 q11EdgeS001G022082P00LogP4 q11EdgeS001G022082P00LogP5 q11EdgeS001G022082P00LogP4_exact hBridge19
theorem q11EdgeS001G022082P00LogP6_exact : (q11EdgeS001G022082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P00LogP6 := by
  have hBridge1 : q11EdgeS001G022082P00LogP6 = N3.frac (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961) (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161) := rfl
  have hBridge2 : q11EdgeS001G022082P00LogP5 = N3.frac (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449) (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801) := rfl
  have hBridge3 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hInt4 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge8 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge10 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge9.trans hBridge8
  have hInt11 : (5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27000322906616258430565016163906859953947956692315603968162380958922225164295345457794629342574255124875155644449 : Int) * (30638943912794513437089 : Int) * (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 : Int) = (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961 : Int) * 5687515085119680712875129952512797991592591297980240996145393236883993291003957557695718162873692806932623966955420308512801 * 5636175558951657133011361 := rfl
  have hBridge15 : (q11EdgeS001G022082P00LogP5 * (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961) (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961 : Int) * 32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 = (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961 : Int) * 32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 := rfl
  have hBridge19 : (q11EdgeS001G022082P00LogP5 * (q11EdgeS001G022082P00LogY ^ 2)) = q11EdgeS001G022082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00LogY ^ 2) 5 q11EdgeS001G022082P00LogP5 q11EdgeS001G022082P00LogP6 q11EdgeS001G022082P00LogP5_exact hBridge19
def q11EdgeS001G022082P00LogPositive : QI := ⟨((1686675661381 : Rat) / 1099511627776), ((1686675661383 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P00LogPositive_exact : logPos q11EdgeS001G022082P00LogArgument q11EdgeS001G022082P00LogK = q11EdgeS001G022082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P00LogArgument q11EdgeS001G022082P00LogK q11EdgeS001G022082P00LogDown q11EdgeS001G022082P00LogUp q11EdgeS001G022082P00LogY q11EdgeS001G022082P00LogH0 q11EdgeS001G022082P00LogP6 q11EdgeS001G022082P00LogPositive
    q11EdgeS001G022082P00LogDown_exact q11EdgeS001G022082P00LogUp_exact q11EdgeS001G022082P00LogY_exact q11EdgeS001G022082P00LogH0_exact q11EdgeS001G022082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00LogDown = N3.frac (1274551462993) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P00LogUp = N3.frac (637275731497) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082P00LogY = N3.frac (175039835217) (2374063090769) := rfl
  have hBridge7 : q11EdgeS001G022082P00LogH0 = N3.frac (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892) (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385) := rfl
  have hBridge8 : q11EdgeS001G022082P00LogP6 = N3.frac (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961) (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274551462993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274551462992 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2374063090769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374063090768 rfl
  have hInt15 : (0 : Int) * 2374063090769 ≤ (175039835217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175039835217 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G022082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175039835217 : Int) * (2193674114045031327902294285761311835373375859250884986970493524375536743392554922109198516815125168274640964961930385749258892 : Int) * (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) = (383980355442240748953620286055900733057507542072280693180734378547859524389361627110616378463260313108022550706774165399775521535551999564 : Int) * 2374063090769 * 2189693307771077074456925031717427226763147649722392783515976396200337417036523659712851492706371730669060227277836818777428385 := rfl
  have hBridge21 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0) = N3.frac (383980355442240748953620286055900733057507542072280693180734378547859524389361627110616378463260313108022550706774165399775521535551999564) (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (383980355442240748953620286055900733057507542072280693180734378547859524389361627110616378463260313108022550706774165399775521535551999564 : Int) * (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) = (767960710884481497907240572111801466115015084144561386361468757095719048778723254221232756926520626216045101413548330799551043071103999128 : Int) * 1 * 5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) = N3.frac (767960710884481497907240572111801466115015084144561386361468757095719048778723254221232756926520626216045101413548330799551043071103999128) (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76102571189234354628410998805176236321788352568813920813114245128277386789021199064955144182501769713047198993842236590001068556716304132655715351952680628321809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175039835217 : Int) * (827261379163156475116427218979752964765716829151339394709572014051886453402023179320349874284359071611081893671011657957583013813568961 : Int) * (76102571189234354628410998805176236321788352568813920813114245128277386789021199064955144182501769713047198993842236590001068556716304132655715351952680628321809 : Int) = (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * 2374063090769 * 32055833513920398238534685512398519772595382401437390506083345842801209565120305589426281499634855634703454747175771090996111896815806223584546932161 := rfl
  have hBridge31 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) = N3.frac (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537) (76102571189234354628410998805176236321788352568813920813114245128277386789021199064955144182501769713047198993842236590001068556716304132655715351952680628321809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2374063090769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175039835217 : Int) * (175039835217 : Int) * (5636175558951657133011361 : Int) = (30638943912794513437089 : Int) * 2374063090769 * 2374063090769 := rfl
  have hBridge36 : (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) = N3.frac (30638943912794513437089) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G022082P00LogY ^ 2) = (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogY) := pow_two q11EdgeS001G022082P00LogY
  have hBridge38 : (q11EdgeS001G022082P00LogY ^ 2) = N3.frac (30638943912794513437089) (5636175558951657133011361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5636175558951657133011361 - (30638943912794513437089 : Int) * 1) * (5636175558951657133011361 : Int) = (5605536615038862619574272 : Int) * 1 * 5636175558951657133011361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2)) = N3.frac (5605536615038862619574272) (5636175558951657133011361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76102571189234354628410998805176236321788352568813920813114245128277386789021199064955144182501769713047198993842236590001068556716304132655715351952680628321809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5636175558951657133011361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75688868247248618191667847990781872393613003826767714460104539490456511367544387838396538099768682528906690070553221642503793064599394228174011743134338219245568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5605536615038862619574272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * 5636175558951657133011361 * (75688868247248618191667847990781872393613003826767714460104539490456511367544387838396538099768682528906690070553221642503793064599394228174011743134338219245568 : Int) = (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * 76102571189234354628410998805176236321788352568813920813114245128277386789021199064955144182501769713047198993842236590001068556716304132655715351952680628321809 * (5605536615038862619574272 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))) = N3.frac (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537) (75688868247248618191667847990781872393613003826767714460104539490456511367544387838396538099768682528906690070553221642503793064599394228174011743134338219245568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75688868247248618191667847990781872393613003826767714460104539490456511367544387838396538099768682528906690070553221642503793064599394228174011743134338219245568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * (37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 : Int) = (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * 1 * 75688868247248618191667847990781872393613003826767714460104539490456511367544387838396538099768682528906690070553221642503793064599394228174011743134338219245568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2)))) = N3.frac (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537) (37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G022082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G022082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G022082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G022082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637275731497 : Int) * 1099511627776 - (1274551462993 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G022082P00LogUp - q11EdgeS001G022082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274551462993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274551462993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274551462993 : Int) = (1 : Int) * 1099511627776 * (1274551462993 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G022082P00LogUp - q11EdgeS001G022082P00LogDown) / q11EdgeS001G022082P00LogDown) = N3.frac (1) (1274551462993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((767960710884481497907240572111801466115015084144561386361468757095719048778723254221232756926520626216045101413548330799551043071103999128 : Int) * 37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 - (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * 5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065) * (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) = (2152415941887061768959323304485807812287153843558833644715667427117370800826384836993720896448000933232471172633595249237412652611322676284345669218916955238295663 : Int) * 5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 * 37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) = N3.frac (2152415941887061768959323304485807812287153843558833644715667427117370800826384836993720896448000933232471172633595249237412652611322676284345669218916955238295663) (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G022082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2152415941887061768959323304485807812287153843558833644715667427117370800826384836993720896448000933232471172633595249237412652611322676284345669218916955238295663 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840) * (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 : Int) = (2131545382275407620836487635748390329074398278794564122614386383968361745452297819952152082450576735104583353410160576488446608666384875178878429798514366065013162385408679757631 : Int) * 14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogK : Rat) * L2.lo)) = N3.frac (2131545382275407620836487635748390329074398278794564122614386383968361745452297819952152082450576735104583353410160576488446608666384875178878429798514366065013162385408679757631) (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((767960710884481497907240572111801466115015084144561386361468757095719048778723254221232756926520626216045101413548330799551043071103999128 : Int) * 37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 + (144803695490107066761965981299989533811958280785534189604804006912237013291484686362648484049520877695262877379266195818581297513525345692105899537 : Int) * 5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065) * (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) = (2152415941887173267804850686927214526092754835499868852591872288443366499911707259493955339656500172565189303709420601652994687582102983883431083735099876780939153 : Int) * 5198470062083198405689325782954798638210150544807041996464160038054223156010407476137087421804784131492036751451830881279168167586652078065 * 37844434123624309095833923995390936196806501913383857230052269745228255683772193919198269049884341264453345035276610821251896532299697114087005871567169109622784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) = N3.frac (2152415941887173267804850686927214526092754835499868852591872288443366499911707259493955339656500172565189303709420601652994687582102983883431083735099876780939153) (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274551462993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2152415941887173267804850686927214526092754835499868852591872288443366499911707259493955339656500172565189303709420601652994687582102983883431083735099876780939153 : Int) * 1274551462993 + (1 : Int) * 14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840) * (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) = (2152415941898604824364662489440374203314684028151326354065245896382086302791478397505987649900669230300533690341662809157335522989164429477475969710866719129606033 : Int) * 14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 * 1274551462993 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogUp - q11EdgeS001G022082P00LogDown) / q11EdgeS001G022082P00LogDown)) = N3.frac (2152415941898604824364662489440374203314684028151326354065245896382086302791478397505987649900669230300533690341662809157335522989164429477475969710866719129606033) (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G022082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2152415941898604824364662489440374203314684028151326354065245896382086302791478397505987649900669230300533690341662809157335522989164429477475969710866719129606033 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840) * (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 : Int) = (2131545382276508452386559294763069008448265533630545847374548687486468308260547656703717301407445182063682663796482455178551278814757977703206114279355099656966188634446109587649 : Int) * 14570107137595359001896060738225510435770503236652785033570123851912878438252294658891333584205471386814537838581495166181980164935383388923497260553360107204771840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogUp - q11EdgeS001G022082P00LogDown) / q11EdgeS001G022082P00LogDown)) + ((q11EdgeS001G022082P00LogK : Rat) * L2.hi)) = N3.frac (2131545382276508452386559294763069008448265533630545847374548687486468308260547656703717301407445182063682663796482455178551278814757977703206114279355099656966188634446109587649) (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686675661381 : Int) * 1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 ≤ (2131545382275407620836487635748390329074398278794564122614386383968361745452297819952152082450576735104583353410160576488446608666384875178878429798514366065013162385408679757631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1117395802062176790151084645135166976957239208082419711909245497359486946412739458199329715721901982923464445760294221989902187921288981784248350135143902942112551311961967558656 rfl
  have hInt114 : (2131545382275407620836487635748390329074398278794564122614386383968361745452297819952152082450576735104583353410160576488446608666384875178878429798514366065013162385408679757631 : Int) * 1099511627776 < ((1686675661381 : Int)+1) * 1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272117894379031000404493657079027362391601814089820071718276384880129298690361762779534342220056576762675408535578958989061679736885856179189422668483121441887448688038032441343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogK : Rat) * L2.lo))) = N3.frac (1686675661381) 1099511627776 := root129_rdn_cert (1686675661381 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686675661383 : Int)-1) * 1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 < (2131545382276508452386559294763069008448265533630545847374548687486468308260547656703717301407445182063682663796482455178551278814757977703206114279355099656966188634446109587649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938259195147436052269685378883754478463272271944237467428841977847030469709380248312744509272343480941156835503813579668203714961981147370939054025752144566512576866432134938623 rfl
  have hInt118 : (2131545382276508452386559294763069008448265533630545847374548687486468308260547656703717301407445182063682663796482455178551278814757977703206114279355099656966188634446109587649 : Int) * 1099511627776 ≤ (1686675661383 : Int) * 1389513696441207790555578302214194339348841022172239783627521882239616245103101220978864057941958559686139854295873180978963867658174837963437772803627024384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451254501293771738285892923330439860885568750228002316198679904392585775393720972666119548669615078744983018792059601310760152696193690592498718777874879817487423133567865061376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogUp - q11EdgeS001G022082P00LogDown) / q11EdgeS001G022082P00LogDown)) + ((q11EdgeS001G022082P00LogK : Rat) * L2.hi))) = N3.frac (1686675661383) 1099511627776 := root129_rup_cert (1686675661383 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G022082P00LogPositive.lo = N3.frac (1686675661381) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G022082P00LogPositive.hi = N3.frac (1686675661383) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686675661381 : Int) * 1099511627776 = (1686675661381 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogK : Rat) * L2.lo))) = q11EdgeS001G022082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686675661383 : Int) * 1099511627776 = (1686675661383 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P00LogY * q11EdgeS001G022082P00LogP6) / ((1 : Rat) - (q11EdgeS001G022082P00LogY ^ 2))))) + ((q11EdgeS001G022082P00LogUp - q11EdgeS001G022082P00LogDown) / q11EdgeS001G022082P00LogDown)) + ((q11EdgeS001G022082P00LogK : Rat) * L2.hi))) = q11EdgeS001G022082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G022082P00LogValue : QI := ⟨((1686675661381 : Rat) / 1099511627776), ((1686675661383 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P00LogValue_exact : logI q11EdgeS001G022082P00LogArgument = q11EdgeS001G022082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P00LogArgument q11EdgeS001G022082P00LogK q11EdgeS001G022082P00LogPositive q11EdgeS001G022082P00LogValue q11EdgeS001G022082P00LogK_exact q11EdgeS001G022082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00LogArgument = N3.frac (454898306113340597080742307680950290911761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (454898306113340597080742307680950290911761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454898306113340597080742307680950290911760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P00LogPositive.lo = N3.frac (1686675661381) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082P00LogPositive.hi = N3.frac (1686675661383) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082P00LogValue.lo = N3.frac (1686675661381) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082P00LogValue.hi = N3.frac (1686675661383) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1686675661381 : Int) * 1099511627776 = (1686675661381 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082P00LogPositive.lo = q11EdgeS001G022082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1686675661383 : Int) * 1099511627776 = (1686675661383 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082P00LogPositive.hi = q11EdgeS001G022082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P00AtanMagnitude : Rat := ((673587172247267473431 : Rat) / 34331144712500000000)
def q11EdgeS001G022082P00AtanReduced : Rat := ((34331144712500000000 : Rat) / 673587172247267473431)
def q11EdgeS001G022082P00AtanRatio : Rat := ((34331144712500000000 : Rat) / 673587172247267473431)
def q11EdgeS001G022082P00AtanDown : Rat := ((56039506631 : Rat) / 1099511627776)
def q11EdgeS001G022082P00AtanUp : Rat := ((7004938329 : Rat) / 137438953472)
def q11EdgeS001G022082P00AtanIndex : Nat := 0
theorem q11EdgeS001G022082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P00AtanArgument = q11EdgeS001G022082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P00AtanArgument = N3.frac (673587172247267473431) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (673587172247267473431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673587172247267473431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P00AtanMagnitude = N3.frac (673587172247267473431) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673587172247267473431 : Int) * 34331144712500000000 = (673587172247267473431 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082P00AtanArgument = q11EdgeS001G022082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P00AtanMagnitude = q11EdgeS001G022082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P00AtanMagnitude = N3.frac (673587172247267473431) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (673587172247267473431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639256027534767473430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (673587172247267473431 : Int) = (34331144712500000000 : Int) * 1 * (673587172247267473431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P00AtanMagnitude) = N3.frac (34331144712500000000) (673587172247267473431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P00AtanReduced = N3.frac (34331144712500000000) (673587172247267473431) := rfl
  have hInt14 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 673587172247267473431 = (34331144712500000000 : Int) * 673587172247267473431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P00AtanMagnitude) = q11EdgeS001G022082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P00AtanIndex_exact : atIdx q11EdgeS001G022082P00AtanReduced = q11EdgeS001G022082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P00AtanReduced = N3.frac (34331144712500000000) (673587172247267473431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673587172247267473431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673587172247267473430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 673587172247267473431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398938014547267473430 rfl
  have hBridge13 : q11EdgeS001G022082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P00AtanIndex]
theorem q11EdgeS001G022082P00AtanRatio_exact : (q11EdgeS001G022082P00AtanReduced - (q11EdgeS001G022082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P00AtanReduced * ((q11EdgeS001G022082P00AtanIndex : Rat) / 4)) = q11EdgeS001G022082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P00AtanReduced = N3.frac (34331144712500000000) (673587172247267473431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 673587172247267473431) * (673587172247267473431 : Int) = (34331144712500000000 : Int) * 673587172247267473431 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P00AtanReduced - ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (673587172247267473431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673587172247267473431 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P00AtanReduced * ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P00AtanReduced * ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (673587172247267473431 : Int) = (34331144712500000000 : Int) * 673587172247267473431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P00AtanReduced - ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P00AtanReduced * ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (673587172247267473431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P00AtanRatio = N3.frac (34331144712500000000) (673587172247267473431) := rfl
  have hInt35 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673587172247267473431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 673587172247267473431 = (34331144712500000000 : Int) * 673587172247267473431 := rfl
  have hBridge38 : ((q11EdgeS001G022082P00AtanReduced - ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P00AtanReduced * ((q11EdgeS001G022082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P00AtanDown_exact : rdn q11EdgeS001G022082P00AtanRatio = q11EdgeS001G022082P00AtanDown := by
  have hBridge1 : q11EdgeS001G022082P00AtanRatio = N3.frac (34331144712500000000) (673587172247267473431) := rfl
  have hInt2 : 0 < (673587172247267473431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56039506631 : Int) * 673587172247267473431 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547005785432859179039 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((56039506631 : Int)+1) * 673587172247267473431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126581386814408294391 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P00AtanRatio) = N3.frac (56039506631) 1099511627776 := root129_rdn_cert (56039506631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56039506631 : Int) * 1099511627776 = (56039506631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P00AtanRatio) = q11EdgeS001G022082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P00AtanUp_exact : rup q11EdgeS001G022082P00AtanRatio = q11EdgeS001G022082P00AtanUp := by
  have hBridge1 : q11EdgeS001G022082P00AtanRatio = N3.frac (34331144712500000000) (673587172247267473431) := rfl
  have hInt2 : 0 < (673587172247267473431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56039506632 : Int)-1) * 673587172247267473431 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547005785432859179038 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (56039506632 : Int) * 673587172247267473431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126581386814408294392 rfl
  have hBridge5 : (rup q11EdgeS001G022082P00AtanRatio) = N3.frac (56039506632) 1099511627776 := root129_rup_cert (56039506632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P00AtanUp = N3.frac (7004938329) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56039506632 : Int) * 137438953472 = (7004938329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P00AtanRatio) = q11EdgeS001G022082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P00AtanH0 : Rat := ((8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G022082P00AtanH1 : Rat := ((2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G022082P00AtanH2 : Rat := ((1222157675997311450771589488825120897755644973030662859502519823135699215893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G022082P00AtanH3 : Rat := ((144396949651135418211086959410223831948523310903775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G022082P00AtanH4 : Rat := ((13269920179029907885036487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G022082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P00AtanP1 : Rat := ((3140426303445892970161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G022082P00AtanP2 : Rat := ((9862277367374835832831617630404998436365921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G022082P00AtanP3 : Rat := ((30971755256383048657621696285473451696448947535351824269730283281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G022082P00AtanP4 : Rat := ((97264514871033922590092218058257346642773064871728276688735233803033300961533010178241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G022082P00AtanP5 : Rat := ((305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G022082P00AtanP6 : Rat := ((959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G022082P00AtanH6_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 6 0 = q11EdgeS001G022082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P00AtanH5_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 5 1 = q11EdgeS001G022082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3140426303445892970161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH6)) = q11EdgeS001G022082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P00AtanDown ^ 2) 5 0 q11EdgeS001G022082P00AtanH6 q11EdgeS001G022082P00AtanH5 q11EdgeS001G022082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_708e9ae9bda5dee5 : q11EdgeS001G022082P00AtanH4 = N3.frac (13269920179029907885036487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanH4_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 4 2 = q11EdgeS001G022082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH4 = N3.frac (13269920179029907885036487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_708e9ae9bda5dee5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3140426303445892970161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3140426303445892970161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH5) = N3.frac (-3140426303445892970161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3140426303445892970161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269920179029907885036487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH5)) = N3.frac (13269920179029907885036487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269920179029907885036487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269920179029907885036487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH5)) = q11EdgeS001G022082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P00AtanDown ^ 2) 4 1 q11EdgeS001G022082P00AtanH5 q11EdgeS001G022082P00AtanH4 q11EdgeS001G022082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_035c24cc0b341e1d : q11EdgeS001G022082P00AtanH3 = N3.frac (144396949651135418211086959410223831948523310903775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanH3_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 3 3 = q11EdgeS001G022082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH3 = N3.frac (144396949651135418211086959410223831948523310903775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_035c24cc0b341e1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P00AtanH4 = N3.frac (13269920179029907885036487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_708e9ae9bda5dee5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3140426303445892970161 : Int) * (13269920179029907885036487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41673206374852955868262718384026713916287264407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH4) = N3.frac (-41673206374852955868262718384026713916287264407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41673206374852955868262718384026713916287264407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144396949651135418211086959410223831948523310903775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH4)) = N3.frac (144396949651135418211086959410223831948523310903775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144396949651135418211086959410223831948523310903775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144396949651135418211086959410223831948523310903775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH4)) = q11EdgeS001G022082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P00AtanDown ^ 2) 3 2 q11EdgeS001G022082P00AtanH4 q11EdgeS001G022082P00AtanH3 q11EdgeS001G022082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97931823ef573ca4 : q11EdgeS001G022082P00AtanH2 = N3.frac (1222157675997311450771589488825120897755644973030662859502519823135699215893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanH2_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 2 4 = q11EdgeS001G022082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH2 = N3.frac (1222157675997311450771589488825120897755644973030662859502519823135699215893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97931823ef573ca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P00AtanH3 = N3.frac (144396949651135418211086959410223831948523310903775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_035c24cc0b341e1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3140426303445892970161 : Int) * (144396949651135418211086959410223831948523310903775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-453467978821777925927135837944326742560273500828215695150654872017257775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH3) = N3.frac (-453467978821777925927135837944326742560273500828215695150654872017257775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-453467978821777925927135837944326742560273500828215695150654872017257775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222157675997311450771589488825120897755644973030662859502519823135699215893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH3)) = N3.frac (1222157675997311450771589488825120897755644973030662859502519823135699215893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222157675997311450771589488825120897755644973030662859502519823135699215893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222157675997311450771589488825120897755644973030662859502519823135699215893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH3)) = q11EdgeS001G022082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P00AtanDown ^ 2) 2 3 q11EdgeS001G022082P00AtanH3 q11EdgeS001G022082P00AtanH2 q11EdgeS001G022082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_688b452e0f2c7987 : q11EdgeS001G022082P00AtanH1 = N3.frac (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanH1_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 1 5 = q11EdgeS001G022082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH1 = N3.frac (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_688b452e0f2c7987
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P00AtanH2 = N3.frac (1222157675997311450771589488825120897755644973030662859502519823135699215893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97931823ef573ca4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3140426303445892970161 : Int) * (1222157675997311450771589488825120897755644973030662859502519823135699215893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3838096112660260153441695576459854206834042015445394605335777751504465762688610161505048545968773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH2) = N3.frac (-3838096112660260153441695576459854206834042015445394605335777751504465762688610161505048545968773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3838096112660260153441695576459854206834042015445394605335777751504465762688610161505048545968773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH2)) = N3.frac (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH2)) = q11EdgeS001G022082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P00AtanDown ^ 2) 1 4 q11EdgeS001G022082P00AtanH2 q11EdgeS001G022082P00AtanH1 q11EdgeS001G022082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c60a83c4a9cc86f1 : q11EdgeS001G022082P00AtanH0 = N3.frac (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanH0_exact : hsum (-q11EdgeS001G022082P00AtanDown ^ 2) 0 6 = q11EdgeS001G022082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge8 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (-3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P00AtanH0 = N3.frac (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c60a83c4a9cc86f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P00AtanH1 = N3.frac (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_688b452e0f2c7987
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3140426303445892970161 : Int) * (2463226930375990885012808375049372838159289681306488554683497279283159317513951225115016161865776507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7735582643509047027148385241105563531487896318798508097728257996498947174810871437844328333314809393358113051122845807627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH1) = N3.frac (-7735582643509047027148385241105563531487896318798508097728257996498947174810871437844328333314809393358113051122845807627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7735582643509047027148385241105563531487896318798508097728257996498947174810871437844328333314809393358113051122845807627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH1)) = N3.frac (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P00AtanDown ^ 2)) * q11EdgeS001G022082P00AtanH1)) = q11EdgeS001G022082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P00AtanDown ^ 2) 0 5 q11EdgeS001G022082P00AtanH1 q11EdgeS001G022082P00AtanH0 q11EdgeS001G022082P00AtanH1_exact hBridge33
theorem q11EdgeS001G022082P00AtanP0_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_854bad4559b195ba : q11EdgeS001G022082P00AtanP1 = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanP1_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP1 = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_854bad4559b195ba
  have hBridge2 : q11EdgeS001G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge10 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3140426303445892970161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00AtanP0 * (q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3140426303445892970161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3140426303445892970161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P00AtanP0 * (q11EdgeS001G022082P00AtanDown ^ 2)) = q11EdgeS001G022082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00AtanDown ^ 2) 0 q11EdgeS001G022082P00AtanP0 q11EdgeS001G022082P00AtanP1 q11EdgeS001G022082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c52876720cb5b77 : q11EdgeS001G022082P00AtanP2 = N3.frac (9862277367374835832831617630404998436365921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanP2_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP2 = N3.frac (9862277367374835832831617630404998436365921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c52876720cb5b77
  have hBridge2 : q11EdgeS001G022082P00AtanP1 = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_854bad4559b195ba
  have hBridge3 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge10 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3140426303445892970161 : Int) * (3140426303445892970161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9862277367374835832831617630404998436365921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00AtanP1 * (q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (9862277367374835832831617630404998436365921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9862277367374835832831617630404998436365921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9862277367374835832831617630404998436365921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P00AtanP1 * (q11EdgeS001G022082P00AtanDown ^ 2)) = q11EdgeS001G022082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00AtanDown ^ 2) 1 q11EdgeS001G022082P00AtanP1 q11EdgeS001G022082P00AtanP2 q11EdgeS001G022082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6965c5a5c90ba101 : q11EdgeS001G022082P00AtanP3 = N3.frac (30971755256383048657621696285473451696448947535351824269730283281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanP3_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP3 = N3.frac (30971755256383048657621696285473451696448947535351824269730283281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6965c5a5c90ba101
  have hBridge2 : q11EdgeS001G022082P00AtanP2 = N3.frac (9862277367374835832831617630404998436365921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c52876720cb5b77
  have hBridge3 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge10 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9862277367374835832831617630404998436365921 : Int) * (3140426303445892970161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30971755256383048657621696285473451696448947535351824269730283281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00AtanP2 * (q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (30971755256383048657621696285473451696448947535351824269730283281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30971755256383048657621696285473451696448947535351824269730283281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30971755256383048657621696285473451696448947535351824269730283281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P00AtanP2 * (q11EdgeS001G022082P00AtanDown ^ 2)) = q11EdgeS001G022082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00AtanDown ^ 2) 2 q11EdgeS001G022082P00AtanP2 q11EdgeS001G022082P00AtanP3 q11EdgeS001G022082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9dc5bd85942ba9a : q11EdgeS001G022082P00AtanP4 = N3.frac (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanP4_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP4 = N3.frac (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9dc5bd85942ba9a
  have hBridge2 : q11EdgeS001G022082P00AtanP3 = N3.frac (30971755256383048657621696285473451696448947535351824269730283281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6965c5a5c90ba101
  have hBridge3 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge10 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30971755256383048657621696285473451696448947535351824269730283281 : Int) * (3140426303445892970161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00AtanP3 * (q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P00AtanP3 * (q11EdgeS001G022082P00AtanDown ^ 2)) = q11EdgeS001G022082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00AtanDown ^ 2) 3 q11EdgeS001G022082P00AtanP3 q11EdgeS001G022082P00AtanP4 q11EdgeS001G022082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c70ab4e431bd5c54 : q11EdgeS001G022082P00AtanP5 = N3.frac (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanP5_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP5 = N3.frac (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c70ab4e431bd5c54
  have hBridge2 : q11EdgeS001G022082P00AtanP4 = N3.frac (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9dc5bd85942ba9a
  have hBridge3 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge10 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97264514871033922590092218058257346642773064871728276688735233803033300961533010178241 : Int) * (3140426303445892970161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00AtanP4 * (q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P00AtanP4 * (q11EdgeS001G022082P00AtanDown ^ 2)) = q11EdgeS001G022082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00AtanDown ^ 2) 4 q11EdgeS001G022082P00AtanP4 q11EdgeS001G022082P00AtanP5 q11EdgeS001G022082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ae73b9c2190a887 : q11EdgeS001G022082P00AtanP6 = N3.frac (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanP6_exact : (q11EdgeS001G022082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P00AtanP6 = N3.frac (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ae73b9c2190a887
  have hBridge2 : q11EdgeS001G022082P00AtanP5 = N3.frac (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c70ab4e431bd5c54
  have hBridge3 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56039506631 : Int) * (56039506631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3140426303445892970161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P00AtanDown ^ 2) = (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanDown) := pow_two q11EdgeS001G022082P00AtanDown
  have hBridge10 : (q11EdgeS001G022082P00AtanDown ^ 2) = N3.frac (3140426303445892970161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305452040892899146734305558394445730960842126209345844923309925807970671015478742583444925789245923504466801 : Int) * (3140426303445892970161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P00AtanP5 * (q11EdgeS001G022082P00AtanDown ^ 2)) = N3.frac (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P00AtanP5 * (q11EdgeS001G022082P00AtanDown ^ 2)) = q11EdgeS001G022082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P00AtanDown ^ 2) 5 q11EdgeS001G022082P00AtanP5 q11EdgeS001G022082P00AtanP6 q11EdgeS001G022082P00AtanP5_exact hBridge19
def q11EdgeS001G022082P00AtanSeries : QI := ⟨((7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Rat) / (45045 * 2 ^ 520)), ((7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G022082P00AtanShifted : QI := ⟨((7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Rat) / (45045 * 2 ^ 520)), ((7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G022082P00AtanPositive : QI := ⟨((4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G022082P00AtanValue : QI := ⟨((1671117768659 : Rat) / 1099511627776), ((1671117768661 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a0d540555bab8e6f : q11EdgeS001G022082P00AtanSeries.lo = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46093305f67fd283 : q11EdgeS001G022082P00AtanSeries.hi = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanSeries_exact : atser q11EdgeS001G022082P00AtanRatio = q11EdgeS001G022082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P00AtanRatio q11EdgeS001G022082P00AtanDown q11EdgeS001G022082P00AtanUp q11EdgeS001G022082P00AtanH0 q11EdgeS001G022082P00AtanP6 q11EdgeS001G022082P00AtanSeries
    q11EdgeS001G022082P00AtanDown_exact q11EdgeS001G022082P00AtanUp_exact q11EdgeS001G022082P00AtanH0_exact q11EdgeS001G022082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00AtanDown = N3.frac (56039506631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P00AtanUp = N3.frac (7004938329) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G022082P00AtanH0 = N3.frac (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c60a83c4a9cc86f1
  have hBridge7 : q11EdgeS001G022082P00AtanP6 = N3.frac (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ae73b9c2190a887
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56039506631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56039506631 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (56039506631 : Int) * (8939760244927629216130611545749330581020942675834460963860506412416845063113543867953876820782362776532046377834447218740213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (500979753525172061572460737880104770958934199832296158642571500457651809650451055094110668500390417423315184174653036334811673879852403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanH0) = N3.frac (500979753525172061572460737880104770958934199832296158642571500457651809650451055094110668500390417423315184174653036334811673879852403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56039506631 : Int) * (959249623661291004086143759052601891559721109561731987862217151698048388391217753573484627836320741056484571794534806848508124961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) = N3.frac (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) / (13 : Rat)) = N3.frac (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((500979753525172061572460737880104770958934199832296158642571500457651809650451055094110668500390417423315184174653036334811673879852403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanH0) - ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) / (13 : Rat))) = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((500979753525172061572460737880104770958934199832296158642571500457651809650451055094110668500390417423315184174653036334811673879852403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (53755875645951171721506101280647549979864134051795357237649529586944715571008510723546215747410063351077701106629028877947275281209336116391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7873415668829796259643220564140617480411774620870755696016674094547812793777615843730424565130928028182248081086495508647195410661186121672257932440938686326879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanH0) + ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) / (13 : Rat))) = N3.frac (7873415668829796259643220564140617480411774620870755696016674094547812793777615843730424565130928028182248081086495508647195410661186121672257932440938686326879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7004938329 : Int) * 1099511627776 - (56039506631 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G022082P00AtanUp - q11EdgeS001G022082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7873415668829796259643220564140617480411774620870755696016674094547812793777615843730424565130928028182248081086495508647195410661186121672257932440938686326879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanH0) + ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P00AtanUp - q11EdgeS001G022082P00AtanDown)) = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P00AtanSeries.lo = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0d540555bab8e6f
  have hBridge52 : q11EdgeS001G022082P00AtanSeries.hi = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46093305f67fd283
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanH0) - ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) / (13 : Rat))) = q11EdgeS001G022082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanH0) + ((q11EdgeS001G022082P00AtanDown * q11EdgeS001G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P00AtanUp - q11EdgeS001G022082P00AtanDown)) = q11EdgeS001G022082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1d3276a1f37730f : q11EdgeS001G022082P00AtanShifted.lo = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18e58600cf19ef2c : q11EdgeS001G022082P00AtanShifted.hi = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanShifted_exact : atanS q11EdgeS001G022082P00AtanReduced = q11EdgeS001G022082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P00AtanReduced q11EdgeS001G022082P00AtanRatio q11EdgeS001G022082P00AtanIndex q11EdgeS001G022082P00AtanSeries q11EdgeS001G022082P00AtanShifted
    q11EdgeS001G022082P00AtanIndex_exact q11EdgeS001G022082P00AtanRatio_exact q11EdgeS001G022082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00AtanSeries.lo = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0d540555bab8e6f
  have hBridge5 : q11EdgeS001G022082P00AtanSeries.hi = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46093305f67fd283
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P00AtanSeries.lo) = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P00AtanSeries.hi) = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P00AtanShifted.lo = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1d3276a1f37730f
  have hBridge17 : q11EdgeS001G022082P00AtanShifted.hi = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18e58600cf19ef2c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P00AtanSeries.lo) = q11EdgeS001G022082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P00AtanSeries.hi) = q11EdgeS001G022082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b934907c8eb1dda2 : q11EdgeS001G022082P00AtanPositive.lo = N3.frac (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_864df5e9b6101678 : q11EdgeS001G022082P00AtanPositive.hi = N3.frac (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P00AtanPositive_exact : atanP q11EdgeS001G022082P00AtanMagnitude = q11EdgeS001G022082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P00AtanMagnitude q11EdgeS001G022082P00AtanReduced q11EdgeS001G022082P00AtanShifted q11EdgeS001G022082P00AtanPositive
    q11EdgeS001G022082P00AtanReduced_exact q11EdgeS001G022082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00AtanMagnitude = N3.frac (673587172247267473431) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (673587172247267473431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639256027534767473430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P00AtanShifted.lo = N3.frac (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1d3276a1f37730f
  have hBridge24 : q11EdgeS001G022082P00AtanShifted.hi = N3.frac (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18e58600cf19ef2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7873415668970415423092204434203201527627807797113201299353017720038263519023940713705560907489247216594743076927389912759559171989511575736731473252560527304799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P00AtanShifted.hi) = N3.frac (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7873415668829795887115002337698997450374492745983234335558225115605987136866375806203545658041948714006972951534756485678726741722015997497640233660239399737249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P00AtanShifted.lo) = N3.frac (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P00AtanPositive.lo = N3.frac (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b934907c8eb1dda2
  have hBridge46 : q11EdgeS001G022082P00AtanPositive.hi = N3.frac (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_864df5e9b6101678
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P00AtanShifted.hi) = q11EdgeS001G022082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P00AtanShifted.lo) = q11EdgeS001G022082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P00AtanValue_exact : atanI q11EdgeS001G022082P00AtanArgument = q11EdgeS001G022082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P00AtanArgument q11EdgeS001G022082P00AtanMagnitude q11EdgeS001G022082P00AtanPositive q11EdgeS001G022082P00AtanValue
    q11EdgeS001G022082P00AtanMagnitude_exact q11EdgeS001G022082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00AtanArgument = N3.frac (673587172247267473431) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (673587172247267473431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673587172247267473431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P00AtanPositive.lo = N3.frac (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b934907c8eb1dda2
  have hBridge10 : q11EdgeS001G022082P00AtanPositive.hi = N3.frac (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_864df5e9b6101678
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671117768659 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1895601966380375978872753818432961999768316595488774241453682009239710303908517832491063647744847196037490784018717467130000757737090709004380219908490409920112748749737951232 rfl
  have hInt13 : (4482101109574347016627142926886037425920573456304581392751395696443412752754971246474297618764196845591167322503049052247685354734602524585709781166265886485999859465228030557 : Int) * 1099511627776 < ((1671117768659 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1053395632273258231822128779439022076463656223791422827391815184278096633272453474003274378431559859139743029711801400842203068685097441597363450596778428479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P00AtanPositive.lo) = N3.frac (1671117768659) 1099511627776 := root129_rdn_cert (1671117768659 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671117768661 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1895609795075640829073579595856476150906672783393186707824544388708801757168227275793508804039608097378357831807872520720141697933562578895370180967958832825878453218101428223 rfl
  have hInt17 : (4482101109577029121438816360628668620298123855224002023348978454148522622951752384394668621556320011575462631053437798092587645291206313273697998319165422964402826780156718499 : Int) * 1099511627776 ≤ (1671117768661 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1053387803577993381621303002015507925325300035887010361020952804809005180012744030700829222136798957798875981922646347252062128488625571706373489537310005574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G022082P00AtanPositive.hi) = N3.frac (1671117768661) 1099511627776 := root129_rup_cert (1671117768661 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P00AtanValue.lo = N3.frac (1671117768659) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082P00AtanValue.hi = N3.frac (1671117768661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671117768659 : Int) * 1099511627776 = (1671117768659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P00AtanPositive.lo) = q11EdgeS001G022082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671117768661 : Int) * 1099511627776 = (1671117768661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P00AtanPositive.hi) = q11EdgeS001G022082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P00 : EV := ⟨⟨((-183871221879 : Rat) / 549755813888), ((-367742443755 : Rat) / 1099511627776)⟩, ⟨((1686675661381 : Rat) / 2199023255552), ((1686675661383 : Rat) / 2199023255552)⟩, ⟨((1671117768659 : Rat) / 1099511627776), ((1671117768661 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082P00AtU_exact : edge q11EdgeS001G022082P00U q11EdgeS001G022082Y = q11EdgeS001G022082P00 := by
  refine q11Edge082_exact q11EdgeS001G022082P00U q11EdgeS001G022082Y q11EdgeS001G022082P00LogArgument q11EdgeS001G022082P00AtanArgument q11EdgeS001G022082P00LogValue q11EdgeS001G022082P00AtanValue q11EdgeS001G022082P00
    q11EdgeS001G022082P00LogArgument_exact q11EdgeS001G022082P00AtanArgument_exact q11EdgeS001G022082P00LogValue_exact q11EdgeS001G022082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P00U = N3.frac (673587172247267473431) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (673587172247267473431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673587172247267473431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P00LogValue.lo = N3.frac (1686675661381) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082P00LogValue.hi = N3.frac (1686675661383) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1686675661381 : Int) * (2199023255552 : Int) = (1686675661381 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) = N3.frac (1686675661381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1686675661383 : Int) * (2199023255552 : Int) = (1686675661383 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) = N3.frac (1686675661383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P00AtanValue.lo = N3.frac (1671117768659) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082P00AtanValue.hi = N3.frac (1671117768661) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1686675661381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512347594171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) - (1 : Rat)) = N3.frac (-512347594171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673587172247267473431 : Int) * (-512347594171 : Int) * (688776326385117682757732925440000 : Int) = (-345110767165334469541114512970701 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) - (1 : Rat))) = N3.frac (-345110767165334469541114512970701) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1671117768659 : Int) * (2152426019953492758617915392 : Int) = (358571162171638912909609375 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.lo) = N3.frac (358571162171638912909609375) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-345110767165334469541114512970701 : Int) * 2152426019953492758617915392 + (358571162171638912909609375 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-230367995270410017410039512970701 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.lo)) = N3.frac (-230367995270410017410039512970701) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1686675661383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512347594169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) - (1 : Rat)) = N3.frac (-512347594169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673587172247267473431 : Int) * (-512347594169 : Int) * (688776326385117682757732925440000 : Int) = (-345110767163987295196619978023839 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) - (1 : Rat))) = N3.frac (-345110767163987295196619978023839) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1671117768661 : Int) * (2152426019953492758617915392 : Int) = (358571162172068052218515625 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.hi) = N3.frac (358571162172068052218515625) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-345110767163987295196619978023839 : Int) * 2152426019953492758617915392 + (358571162172068052218515625 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-230367995268925518486694978023839 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.hi)) = N3.frac (-230367995268925518486694978023839) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-367742443758 : Int) * 688776326385117682757732925440000 ≤ (-230367995270410017410039512970701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258603370297842122310285497729024 rfl
  have hInt80 : (-230367995270410017410039512970701 : Int) * 1099511627776 < ((-367742443758 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430172956087275560447447427710975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.lo))) = N3.frac (-367742443758) 1099511627776 := root129_rdn_cert (-367742443758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-367742443755 : Int)-1) * 688776326385117682757732925440000 < (-230367995268925518486694978023839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513274545165875822292774930087935 rfl
  have hInt84 : (-230367995268925518486694978023839 : Int) * 1099511627776 ≤ (-367742443755 : Int) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175501781219241860464957995352064 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.hi))) = N3.frac (-367742443755) 1099511627776 := root129_rup_cert (-367742443755 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P00.g.lo = N3.frac (-183871221879) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-367742443758 : Int) * 549755813888 = (-183871221879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.lo))) = q11EdgeS001G022082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P00.g.hi = N3.frac (-367742443755) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-367742443755 : Int) * 1099511627776 = (-367742443755 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P00AtanValue.hi))) = q11EdgeS001G022082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P00.l.lo = N3.frac (1686675661381) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1686675661381 : Int) * 2199023255552 = (1686675661381 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.lo) = q11EdgeS001G022082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P00.l.hi = N3.frac (1686675661383) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1686675661383 : Int) * 2199023255552 = (1686675661383 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P00LogValue.hi) = q11EdgeS001G022082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P00.a.lo = N3.frac (1671117768659) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1671117768659 : Int) * 1099511627776 = (1671117768659 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082P00AtanValue.lo = q11EdgeS001G022082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P00.a.hi = N3.frac (1671117768661) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1671117768661 : Int) * 1099511627776 = (1671117768661 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082P00AtanValue.hi = q11EdgeS001G022082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P00_exact : edge (q11EdgeS001G022082X - pinnedEdge 0) q11EdgeS001G022082Y = q11EdgeS001G022082P00 := by
  rw [q11EdgeS001G022082P00U_exact]
  exact q11EdgeS001G022082P00AtU_exact

end Li2Lean.P0.Q11Data
end
