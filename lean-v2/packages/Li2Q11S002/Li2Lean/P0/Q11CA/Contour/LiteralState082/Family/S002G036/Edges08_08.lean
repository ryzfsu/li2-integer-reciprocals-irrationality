/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P08U : Rat := ((5725803695020912304599 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082P08LogArgument : Rat := ((33837174200668574118990776711093641356550801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082P08AtanArgument : Rat := ((817971956431558900657 : Rat) / 146548469850000000000)
theorem q11EdgeS002G036082P08U_exact : q11EdgeS002G036082X - pinnedEdge 8 = q11EdgeS002G036082P08U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (40 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (5725803695020912304599 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 8) = N3.frac (5725803695020912304599) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P08U = N3.frac (5725803695020912304599) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5725803695020912304599 : Int) * 5040134484344442005000 = (5725803695020912304599 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 8) = q11EdgeS002G036082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P08LogArgument_exact : q11EdgeS002G036082P08U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P08LogArgument := by
  have hBridge1 : q11EdgeS002G036082P08U = N3.frac (5725803695020912304599) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5725803695020912304599 : Int) * (5725803695020912304599 : Int) * (25402955620278014310395841134808420025000000 : Int) = (32784827953915132526888276711093641356550801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082P08U * q11EdgeS002G036082P08U) = N3.frac (32784827953915132526888276711093641356550801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08U ^ 2) = (q11EdgeS002G036082P08U * q11EdgeS002G036082P08U) := pow_two q11EdgeS002G036082P08U
  have hBridge8 : (q11EdgeS002G036082P08U ^ 2) = N3.frac (32784827953915132526888276711093641356550801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32784827953915132526888276711093641356550801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (33837174200668574118990776711093641356550801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P08U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P08LogArgument = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33837174200668574118990776711093641356550801 : Int) * 25402955620278014310395841134808420025000000 = (33837174200668574118990776711093641356550801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P08U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P08AtanArgument_exact : q11EdgeS002G036082P08U / q11EdgeS002G036082Y = q11EdgeS002G036082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P08U = N3.frac (5725803695020912304599) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146548469850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5725803695020912304599 : Int) * 1008026896868888401 * (146548469850000000000 : Int) = (817971956431558900657 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P08U / q11EdgeS002G036082Y) = N3.frac (817971956431558900657) (146548469850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P08AtanArgument = N3.frac (817971956431558900657) (146548469850000000000) := rfl
  have hInt10 : (146548469850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146548469850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817971956431558900657 : Int) * 146548469850000000000 = (817971956431558900657 : Int) * 146548469850000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P08U / q11EdgeS002G036082Y) = q11EdgeS002G036082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P08LogK : Int := 0
def q11EdgeS002G036082P08LogDown : Rat := ((1464568416401 : Rat) / 1099511627776)
def q11EdgeS002G036082P08LogUp : Rat := ((732284208201 : Rat) / 549755813888)
def q11EdgeS002G036082P08LogY : Rat := ((365056788625 : Rat) / 2564080044177)
theorem q11EdgeS002G036082P08LogK_exact : logRed q11EdgeS002G036082P08LogArgument = q11EdgeS002G036082P08LogK := by
  have hBridge1 : q11EdgeS002G036082P08LogArgument = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8223179235513533117362727792244456537089201 : Int) * 33837174200668574118990776711093641356550801 + (-10953416304568847838736849441956639681160873 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P08LogArgument.num = (33837174200668574118990776711093641356550801 : Int) ∧ q11EdgeS002G036082P08LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (8223179235513533117362727792244456537089201) (-10953416304568847838736849441956639681160873) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33837174200668574118990776711093641356550801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33837174200668574118990776711093641356550801 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33837174200668574118990776711093641356550801 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33837174200668574118990776711093641356550801 : Int) * 1 * (25402955620278014310395841134808420025000000 : Int) = (33837174200668574118990776711093641356550801 : Int) * 25402955620278014310395841134808420025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P08LogArgument / pow2z (0 : Int)) = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33837174200668574118990776711093641356550801 : Int) * 3 ≤ (4 : Int) * 25402955620278014310395841134808420025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100299879106334884611034405952756030347597 rfl
  have hBridge42 : (q11EdgeS002G036082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt45 : (2 : Int) * 25402955620278014310395841134808420025000000 ≤ (33837174200668574118990776711093641356550801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50705611361449693736180647863664084019652403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33837174200668574118990776711093641356550801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G036082P08LogDown_exact : rdn (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK) = q11EdgeS002G036082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogArgument = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33837174200668574118990776711093641356550801 : Int) * 1 * (25402955620278014310395841134808420025000000 : Int) = (33837174200668574118990776711093641356550801 : Int) * 25402955620278014310395841134808420025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK) = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25402955620278014310395841134808420025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464568416401 : Int) * 25402955620278014310395841134808420025000000 ≤ (33837174200668574118990776711093641356550801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21721495127200893682378810569217178321648576 rfl
  have hInt18 : (33837174200668574118990776711093641356550801 : Int) * 1099511627776 < ((1464568416401 : Int)+1) * 25402955620278014310395841134808420025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3681460493077120628017030565591241703351423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK)) = N3.frac (1464568416401) 1099511627776 := root129_rdn_cert (1464568416401 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P08LogDown = N3.frac (1464568416401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464568416401 : Int) * 1099511627776 = (1464568416401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK)) = q11EdgeS002G036082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P08LogUp_exact : rup (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK) = q11EdgeS002G036082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogArgument = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33837174200668574118990776711093641356550801 : Int) * 1 * (25402955620278014310395841134808420025000000 : Int) = (33837174200668574118990776711093641356550801 : Int) * 25402955620278014310395841134808420025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK) = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25402955620278014310395841134808420025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464568416402 : Int)-1) * 25402955620278014310395841134808420025000000 < (33837174200668574118990776711093641356550801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21721495127200893682378810569217178321648575 rfl
  have hInt18 : (33837174200668574118990776711093641356550801 : Int) * 1099511627776 ≤ (1464568416402 : Int) * 25402955620278014310395841134808420025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3681460493077120628017030565591241703351424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK)) = N3.frac (1464568416402) 1099511627776 := root129_rup_cert (1464568416402 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P08LogUp = N3.frac (732284208201) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464568416402 : Int) * 549755813888 = (732284208201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P08LogArgument / pow2z q11EdgeS002G036082P08LogK)) = q11EdgeS002G036082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P08LogY_exact : logCoordinate q11EdgeS002G036082P08LogDown = q11EdgeS002G036082P08LogY := by
  have hBridge1 : q11EdgeS002G036082P08LogDown = N3.frac (1464568416401) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1464568416401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (365056788625 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P08LogDown - (1 : Rat)) = N3.frac (365056788625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1464568416401 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2564080044177 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P08LogDown + (1 : Rat)) = N3.frac (2564080044177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365056788625 : Int) * 1099511627776 * (2564080044177 : Int) = (365056788625 : Int) * 1099511627776 * (2564080044177 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P08LogDown - (1 : Rat)) / (q11EdgeS002G036082P08LogDown + (1 : Rat))) = N3.frac (365056788625) (2564080044177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P08LogDown = ((q11EdgeS002G036082P08LogDown - (1 : Rat)) / (q11EdgeS002G036082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P08LogDown = N3.frac (365056788625) (2564080044177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt23 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365056788625 : Int) * 2564080044177 = (365056788625 : Int) * 2564080044177 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P08LogDown = q11EdgeS002G036082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P08LogH0 : Rat := ((317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116 : Rat) / 315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991)
def q11EdgeS002G036082P08LogH1 : Rat := ((16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693 : Rat) / 47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079)
def q11EdgeS002G036082P08LogH2 : Rat := ((7401184083704171887429873306904585078370515703166545418349662409484079929376 : Rat) / 36469427575398135495627702638267414007898638126823505679083087368155603943755)
def q11EdgeS002G036082P08LogH3 : Rat := ((161028618143131920372490137519290305644337215614717 : Rat) / 1109419474312339004806938596383530978726395273865519)
def q11EdgeS002G036082P08LogH4 : Rat := ((2722924790100176679710972 : Rat) / 24106523734137996329226873)
def q11EdgeS002G036082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P08LogP1 : Rat := ((133266458921197929390625 : Rat) / 6574506472946726271607329)
def q11EdgeS002G036082P08LogP2 : Rat := ((17759949073395335182251009426074923183837890625 : Rat) / 43224135362818402784685919339618090080249166514241)
def q11EdgeS002G036082P08LogP3 : Rat := ((2366805523632206665956108368083138102358656922631224234165191650390625 : Rat) / 284177357730375081784111968609875953308301076312910433862985096375238472289)
def q11EdgeS002G036082P08LogP4 : Rat := ((315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625 : Rat) / 1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081)
def q11EdgeS002G036082P08LogP5 : Rat := ((42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625 : Rat) / 12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649)
def q11EdgeS002G036082P08LogP6 : Rat := ((5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625 : Rat) / 80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521)
theorem q11EdgeS002G036082P08LogH6_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 6 0 = q11EdgeS002G036082P08LogH6 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P08LogH5_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 5 1 = q11EdgeS002G036082P08LogH5 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133266458921197929390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6574506472946726271607329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH6)) = q11EdgeS002G036082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 5 0 q11EdgeS002G036082P08LogH6 q11EdgeS002G036082P08LogH5 q11EdgeS002G036082P08LogH6_exact hBridge32
theorem q11EdgeS002G036082P08LogH4_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 4 2 = q11EdgeS002G036082P08LogH4 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH4 = N3.frac (2722924790100176679710972) (24106523734137996329226873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72319571202413988987680619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133266458921197929390625 : Int) * (1 : Int) * (72319571202413988987680619 : Int) = (133266458921197929390625 : Int) * 6574506472946726271607329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH5) = N3.frac (133266458921197929390625) (72319571202413988987680619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72319571202413988987680619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24106523734137996329226873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72319571202413988987680619 + (133266458921197929390625 : Int) * 9) * (24106523734137996329226873 : Int) = (2722924790100176679710972 : Int) * 9 * 72319571202413988987680619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH5)) = N3.frac (2722924790100176679710972) (24106523734137996329226873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24106523734137996329226873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24106523734137996329226873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2722924790100176679710972 : Int) * 24106523734137996329226873 = (2722924790100176679710972 : Int) * 24106523734137996329226873 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH5)) = q11EdgeS002G036082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 4 1 q11EdgeS002G036082P08LogH5 q11EdgeS002G036082P08LogH4 q11EdgeS002G036082P08LogH5_exact hBridge32
theorem q11EdgeS002G036082P08LogH3_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 3 3 = q11EdgeS002G036082P08LogH3 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH3 = N3.frac (161028618143131920372490137519290305644337215614717) (1109419474312339004806938596383530978726395273865519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P08LogH4 = N3.frac (2722924790100176679710972) (24106523734137996329226873) := rfl
  have hInt19 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24106523734137996329226873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158488496330334143543848370911932996960913610552217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133266458921197929390625 : Int) * (2722924790100176679710972 : Int) * (158488496330334143543848370911932996960913610552217 : Int) = (362874544685396689805966658193901240489086437500 : Int) * 6574506472946726271607329 * 24106523734137996329226873 := rfl
  have hBridge23 : ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH4) = N3.frac (362874544685396689805966658193901240489086437500) (158488496330334143543848370911932996960913610552217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158488496330334143543848370911932996960913610552217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1109419474312339004806938596383530978726395273865519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158488496330334143543848370911932996960913610552217 + (362874544685396689805966658193901240489086437500 : Int) * 7) * (1109419474312339004806938596383530978726395273865519 : Int) = (161028618143131920372490137519290305644337215614717 : Int) * 7 * 158488496330334143543848370911932996960913610552217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH4)) = N3.frac (161028618143131920372490137519290305644337215614717) (1109419474312339004806938596383530978726395273865519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1109419474312339004806938596383530978726395273865519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1109419474312339004806938596383530978726395273865519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161028618143131920372490137519290305644337215614717 : Int) * 1109419474312339004806938596383530978726395273865519 = (161028618143131920372490137519290305644337215614717 : Int) * 1109419474312339004806938596383530978726395273865519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH4)) = q11EdgeS002G036082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 3 2 q11EdgeS002G036082P08LogH4 q11EdgeS002G036082P08LogH3 q11EdgeS002G036082P08LogH4_exact hBridge32
theorem q11EdgeS002G036082P08LogH2_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 2 4 = q11EdgeS002G036082P08LogH2 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH2 = N3.frac (7401184083704171887429873306904585078370515703166545418349662409484079929376) (36469427575398135495627702638267414007898638126823505679083087368155603943755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P08LogH3 = N3.frac (161028618143131920372490137519290305644337215614717) (1109419474312339004806938596383530978726395273865519) := rfl
  have hInt19 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1109419474312339004806938596383530978726395273865519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7293885515079627099125540527653482801579727625364701135816617473631120788751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133266458921197929390625 : Int) * (161028618143131920372490137519290305644337215614717 : Int) * (7293885515079627099125540527653482801579727625364701135816617473631120788751 : Int) = (21459713724908957660866555850220455358157615560368856506608987170591828125 : Int) * 6574506472946726271607329 * 1109419474312339004806938596383530978726395273865519 := rfl
  have hBridge23 : ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH3) = N3.frac (21459713724908957660866555850220455358157615560368856506608987170591828125) (7293885515079627099125540527653482801579727625364701135816617473631120788751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7293885515079627099125540527653482801579727625364701135816617473631120788751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36469427575398135495627702638267414007898638126823505679083087368155603943755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7293885515079627099125540527653482801579727625364701135816617473631120788751 + (21459713724908957660866555850220455358157615560368856506608987170591828125 : Int) * 5) * (36469427575398135495627702638267414007898638126823505679083087368155603943755 : Int) = (7401184083704171887429873306904585078370515703166545418349662409484079929376 : Int) * 5 * 7293885515079627099125540527653482801579727625364701135816617473631120788751 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH3)) = N3.frac (7401184083704171887429873306904585078370515703166545418349662409484079929376) (36469427575398135495627702638267414007898638126823505679083087368155603943755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36469427575398135495627702638267414007898638126823505679083087368155603943755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36469427575398135495627702638267414007898638126823505679083087368155603943755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7401184083704171887429873306904585078370515703166545418349662409484079929376 : Int) * 36469427575398135495627702638267414007898638126823505679083087368155603943755 = (7401184083704171887429873306904585078370515703166545418349662409484079929376 : Int) * 36469427575398135495627702638267414007898638126823505679083087368155603943755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH3)) = q11EdgeS002G036082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 2 3 q11EdgeS002G036082P08LogH3 q11EdgeS002G036082P08LogH2 q11EdgeS002G036082P08LogH3_exact hBridge32
theorem q11EdgeS002G036082P08LogH1_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 1 5 = q11EdgeS002G036082P08LogH1 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH1 = N3.frac (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693) (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P08LogH2 = N3.frac (7401184083704171887429873306904585078370515703166545418349662409484079929376) (36469427575398135495627702638267414007898638126823505679083087368155603943755) := rfl
  have hInt19 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36469427575398135495627702638267414007898638126823505679083087368155603943755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133266458921197929390625 : Int) * (7401184083704171887429873306904585078370515703166545418349662409484079929376 : Int) * (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) = (197265918931837192041617452611456712786854094940642039731414158565053670617110187664871236943300000 : Int) * 6574506472946726271607329 * 36469427575398135495627702638267414007898638126823505679083087368155603943755 := rfl
  have hBridge23 : ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH2) = N3.frac (197265918931837192041617452611456712786854094940642039731414158565053670617110187664871236943300000) (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 + (197265918931837192041617452611456712786854094940642039731414158565053670617110187664871236943300000 : Int) * 3) * (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) = (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693 : Int) * 3 * 47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH2)) = N3.frac (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693) (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693 : Int) * 47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 = (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693 : Int) * 47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH2)) = q11EdgeS002G036082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 1 4 q11EdgeS002G036082P08LogH2 q11EdgeS002G036082P08LogH1 q11EdgeS002G036082P08LogH2_exact hBridge32
theorem q11EdgeS002G036082P08LogH0_exact : hsum (q11EdgeS002G036082P08LogY ^ 2) 0 6 = q11EdgeS002G036082P08LogH0 := by
  have hBridge1 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt2 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge6 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge8 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P08LogH0 = N3.frac (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116) (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P08LogH1 = N3.frac (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693) (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079) := rfl
  have hInt19 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133266458921197929390625 : Int) * (16181831762872962191298113975001317660592247645933605199108055993852501118289042382331447215287418693 : Int) * (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) = (2156495417896645488908237964620101421312972398726002824113524499181180958129964832741876867723930288072908202219134723953125 : Int) * 6574506472946726271607329 * 47953697531823374997769489567169582843416180652978889478129925505862342343015796583999727935032356079 := rfl
  have hBridge23 : ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH1) = N3.frac (2156495417896645488908237964620101421312972398726002824113524499181180958129964832741876867723930288072908202219134723953125) (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 + (2156495417896645488908237964620101421312972398726002824113524499181180958129964832741876867723930288072908202219134723953125 : Int) * 1) * (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) = (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116 : Int) * 1 * 315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH1)) = N3.frac (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116) (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116 : Int) * 315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 = (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116 : Int) * 315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P08LogY ^ 2) * q11EdgeS002G036082P08LogH1)) = q11EdgeS002G036082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 0 5 q11EdgeS002G036082P08LogH1 q11EdgeS002G036082P08LogH0 q11EdgeS002G036082P08LogH1_exact hBridge32
theorem q11EdgeS002G036082P08LogP0_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P08LogP0 := by
  have hBridge1 : q11EdgeS002G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P08LogP1_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P08LogP1 := by
  have hBridge1 : q11EdgeS002G036082P08LogP1 = N3.frac (133266458921197929390625) (6574506472946726271607329) := rfl
  have hBridge2 : q11EdgeS002G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt4 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge8 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge10 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133266458921197929390625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 1 * 6574506472946726271607329 := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogP0 * (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133266458921197929390625 : Int) * 6574506472946726271607329 = (133266458921197929390625 : Int) * 6574506472946726271607329 := rfl
  have hBridge19 : (q11EdgeS002G036082P08LogP0 * (q11EdgeS002G036082P08LogY ^ 2)) = q11EdgeS002G036082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 0 q11EdgeS002G036082P08LogP0 q11EdgeS002G036082P08LogP1 q11EdgeS002G036082P08LogP0_exact hBridge19
theorem q11EdgeS002G036082P08LogP2_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P08LogP2 := by
  have hBridge1 : q11EdgeS002G036082P08LogP2 = N3.frac (17759949073395335182251009426074923183837890625) (43224135362818402784685919339618090080249166514241) := rfl
  have hBridge2 : q11EdgeS002G036082P08LogP1 = N3.frac (133266458921197929390625) (6574506472946726271607329) := rfl
  have hBridge3 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt4 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge8 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge10 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge9.trans hBridge8
  have hInt11 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43224135362818402784685919339618090080249166514241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133266458921197929390625 : Int) * (133266458921197929390625 : Int) * (43224135362818402784685919339618090080249166514241 : Int) = (17759949073395335182251009426074923183837890625 : Int) * 6574506472946726271607329 * 6574506472946726271607329 := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogP1 * (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (17759949073395335182251009426074923183837890625) (43224135362818402784685919339618090080249166514241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43224135362818402784685919339618090080249166514241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43224135362818402784685919339618090080249166514241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17759949073395335182251009426074923183837890625 : Int) * 43224135362818402784685919339618090080249166514241 = (17759949073395335182251009426074923183837890625 : Int) * 43224135362818402784685919339618090080249166514241 := rfl
  have hBridge19 : (q11EdgeS002G036082P08LogP1 * (q11EdgeS002G036082P08LogY ^ 2)) = q11EdgeS002G036082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 1 q11EdgeS002G036082P08LogP1 q11EdgeS002G036082P08LogP2 q11EdgeS002G036082P08LogP1_exact hBridge19
theorem q11EdgeS002G036082P08LogP3_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P08LogP3 := by
  have hBridge1 : q11EdgeS002G036082P08LogP3 = N3.frac (2366805523632206665956108368083138102358656922631224234165191650390625) (284177357730375081784111968609875953308301076312910433862985096375238472289) := rfl
  have hBridge2 : q11EdgeS002G036082P08LogP2 = N3.frac (17759949073395335182251009426074923183837890625) (43224135362818402784685919339618090080249166514241) := rfl
  have hBridge3 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt4 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge8 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge10 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge9.trans hBridge8
  have hInt11 : (43224135362818402784685919339618090080249166514241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284177357730375081784111968609875953308301076312910433862985096375238472289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17759949073395335182251009426074923183837890625 : Int) * (133266458921197929390625 : Int) * (284177357730375081784111968609875953308301076312910433862985096375238472289 : Int) = (2366805523632206665956108368083138102358656922631224234165191650390625 : Int) * 43224135362818402784685919339618090080249166514241 * 6574506472946726271607329 := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogP2 * (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (2366805523632206665956108368083138102358656922631224234165191650390625) (284177357730375081784111968609875953308301076312910433862985096375238472289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284177357730375081784111968609875953308301076312910433862985096375238472289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284177357730375081784111968609875953308301076312910433862985096375238472289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2366805523632206665956108368083138102358656922631224234165191650390625 : Int) * 284177357730375081784111968609875953308301076312910433862985096375238472289 = (2366805523632206665956108368083138102358656922631224234165191650390625 : Int) * 284177357730375081784111968609875953308301076312910433862985096375238472289 := rfl
  have hBridge19 : (q11EdgeS002G036082P08LogP2 * (q11EdgeS002G036082P08LogY ^ 2)) = q11EdgeS002G036082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 2 q11EdgeS002G036082P08LogP2 q11EdgeS002G036082P08LogP3 q11EdgeS002G036082P08LogP2_exact hBridge19
theorem q11EdgeS002G036082P08LogP4_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P08LogP4 := by
  have hBridge1 : q11EdgeS002G036082P08LogP4 = N3.frac (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625) (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081) := rfl
  have hBridge2 : q11EdgeS002G036082P08LogP3 = N3.frac (2366805523632206665956108368083138102358656922631224234165191650390625) (284177357730375081784111968609875953308301076312910433862985096375238472289) := rfl
  have hBridge3 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt4 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge8 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge10 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge9.trans hBridge8
  have hInt11 : (284177357730375081784111968609875953308301076312910433862985096375238472289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2366805523632206665956108368083138102358656922631224234165191650390625 : Int) * (133266458921197929390625 : Int) * (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 : Int) = (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625 : Int) * 284177357730375081784111968609875953308301076312910433862985096375238472289 * 6574506472946726271607329 := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogP3 * (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625) (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625 : Int) * 1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 = (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625 : Int) * 1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 := rfl
  have hBridge19 : (q11EdgeS002G036082P08LogP3 * (q11EdgeS002G036082P08LogY ^ 2)) = q11EdgeS002G036082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 3 q11EdgeS002G036082P08LogP3 q11EdgeS002G036082P08LogP4 q11EdgeS002G036082P08LogP3_exact hBridge19
theorem q11EdgeS002G036082P08LogP5_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P08LogP5 := by
  have hBridge1 : q11EdgeS002G036082P08LogP5 = N3.frac (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625) (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649) := rfl
  have hBridge2 : q11EdgeS002G036082P08LogP4 = N3.frac (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625) (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081) := rfl
  have hBridge3 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt4 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge8 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge10 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge9.trans hBridge8
  have hInt11 : (1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315415791089595824736242491726192626893041004712503887474205033789140468854963779449462890625 : Int) * (133266458921197929390625 : Int) * (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 : Int) = (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625 : Int) * 1868325877863248376536473619500113617275955090375800888758308785942688662714901165610379010455806081 * 6574506472946726271607329 := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogP4 * (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625) (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625 : Int) * 12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 = (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625 : Int) * 12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 := rfl
  have hBridge19 : (q11EdgeS002G036082P08LogP4 * (q11EdgeS002G036082P08LogY ^ 2)) = q11EdgeS002G036082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 4 q11EdgeS002G036082P08LogP4 q11EdgeS002G036082P08LogP5 q11EdgeS002G036082P08LogP4_exact hBridge19
theorem q11EdgeS002G036082P08LogP6_exact : (q11EdgeS002G036082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P08LogP6 := by
  have hBridge1 : q11EdgeS002G036082P08LogP6 = N3.frac (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625) (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521) := rfl
  have hBridge2 : q11EdgeS002G036082P08LogP5 = N3.frac (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625) (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649) := rfl
  have hBridge3 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hInt4 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge8 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge10 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge9.trans hBridge8
  have hInt11 : (12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42034345566338769863029441689890920869314125826279774328249835230357618241302902528687740081363357603549957275390625 : Int) * (133266458921197929390625 : Int) * (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 : Int) = (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625 : Int) * 12283320577585801174979501826002750720068833187474418499066391650090153509250896578169622914104498518985937407405368202367649 * 6574506472946726271607329 := rfl
  have hBridge15 : (q11EdgeS002G036082P08LogP5 * (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625) (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625 : Int) * 80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 = (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625 : Int) * 80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 := rfl
  have hBridge19 : (q11EdgeS002G036082P08LogP5 * (q11EdgeS002G036082P08LogY ^ 2)) = q11EdgeS002G036082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08LogY ^ 2) 5 q11EdgeS002G036082P08LogP5 q11EdgeS002G036082P08LogP6 q11EdgeS002G036082P08LogP5_exact hBridge19
def q11EdgeS002G036082P08LogPositive : QI := ⟨((78805983065 : Rat) / 274877906944), ((157611966153 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082P08LogPositive_exact : logPos q11EdgeS002G036082P08LogArgument q11EdgeS002G036082P08LogK = q11EdgeS002G036082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P08LogArgument q11EdgeS002G036082P08LogK q11EdgeS002G036082P08LogDown q11EdgeS002G036082P08LogUp q11EdgeS002G036082P08LogY q11EdgeS002G036082P08LogH0 q11EdgeS002G036082P08LogP6 q11EdgeS002G036082P08LogPositive
    q11EdgeS002G036082P08LogDown_exact q11EdgeS002G036082P08LogUp_exact q11EdgeS002G036082P08LogY_exact q11EdgeS002G036082P08LogH0_exact q11EdgeS002G036082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P08LogDown = N3.frac (1464568416401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P08LogUp = N3.frac (732284208201) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082P08LogY = N3.frac (365056788625) (2564080044177) := rfl
  have hBridge7 : q11EdgeS002G036082P08LogH0 = N3.frac (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116) (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991) := rfl
  have hBridge8 : q11EdgeS002G036082P08LogP6 = N3.frac (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625) (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1464568416401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464568416400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2564080044177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564080044176 rfl
  have hInt15 : (0 : Int) * 2564080044177 ≤ (365056788625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365056788625 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G036082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365056788625 : Int) * (317428390242598875646715451498690703236413024210569410966817576851495121028902977005762198329739392275378634992290251918056116 : Int) * (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) = (115879388760366430217625662753278971515627832782434844950204281041610947412667026592425766242675001377208856146221530999097812359500480500 : Int) * 2564080044177 * 315271894824702230157807213534070601815100051811843408142704052352313940070773012173020321462015461987305726790071117194102991 := rfl
  have hBridge21 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0) = N3.frac (115879388760366430217625662753278971515627832782434844950204281041610947412667026592425766242675001377208856146221530999097812359500480500) (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (115879388760366430217625662753278971515627832782434844950204281041610947412667026592425766242675001377208856146221530999097812359500480500 : Int) * (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) = (231758777520732860435251325506557943031255665564869689900408562083221894825334053184851532485350002754417712292443061998195624719000961000 : Int) * 1 * 808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) = N3.frac (231758777520732860435251325506557943031255665564869689900408562083221894825334053184851532485350002754417712292443061998195624719000961000) (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (207066824047171036391432340121030242417721966788798038275468317440684155859186596651052970165444546695950816374092371917602401597231359339675805784038649158139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365056788625 : Int) * (5601768386695923986724351990810714759111426639063322167955357166895025112103894865236759205292882029723336022301824414171278476715087890625 : Int) * (207066824047171036391432340121030242417721966788798038275468317440684155859186596651052970165444546695950816374092371917602401597231359339675805784038649158139217 : Int) = (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * 2564080044177 * 80756770646617570253583327754391271805863604965976709655515902385634666690978411845067107924056550472256944463978244178198616477235920573782620899521 := rfl
  have hBridge31 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) = N3.frac (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625) (207066824047171036391432340121030242417721966788798038275468317440684155859186596651052970165444546695950816374092371917602401597231359339675805784038649158139217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2564080044177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (365056788625 : Int) * (365056788625 : Int) * (6574506472946726271607329 : Int) = (133266458921197929390625 : Int) * 2564080044177 * 2564080044177 := rfl
  have hBridge36 : (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) = N3.frac (133266458921197929390625) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G036082P08LogY ^ 2) = (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogY) := pow_two q11EdgeS002G036082P08LogY
  have hBridge38 : (q11EdgeS002G036082P08LogY ^ 2) = N3.frac (133266458921197929390625) (6574506472946726271607329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6574506472946726271607329 - (133266458921197929390625 : Int) * 1) * (6574506472946726271607329 : Int) = (6441240014025528342216704 : Int) * 1 * 6574506472946726271607329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2)) = N3.frac (6441240014025528342216704) (6574506472946726271607329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (207066824047171036391432340121030242417721966788798038275468317440684155859186596651052970165444546695950816374092371917602401597231359339675805784038649158139217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6574506472946726271607329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202869541328783659818938585183168646216998737188756874947661126078558483407199858614266930086432118177634859692657030547899148454468485810376519535645973221998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6441240014025528342216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * 6574506472946726271607329 * (202869541328783659818938585183168646216998737188756874947661126078558483407199858614266930086432118177634859692657030547899148454468485810376519535645973221998592 : Int) = (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * 207066824047171036391432340121030242417721966788798038275468317440684155859186596651052970165444546695950816374092371917602401597231359339675805784038649158139217 * (6441240014025528342216704 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))) = N3.frac (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625) (202869541328783659818938585183168646216998737188756874947661126078558483407199858614266930086432118177634859692657030547899148454468485810376519535645973221998592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202869541328783659818938585183168646216998737188756874947661126078558483407199858614266930086432118177634859692657030547899148454468485810376519535645973221998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * (101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 : Int) = (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * 1 * 202869541328783659818938585183168646216998737188756874947661126078558483407199858614266930086432118177634859692657030547899148454468485810376519535645973221998592 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2)))) = N3.frac (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625) (101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G036082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G036082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G036082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((732284208201 : Int) * 1099511627776 - (1464568416401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G036082P08LogUp - q11EdgeS002G036082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464568416401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1464568416401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1464568416401 : Int) = (1 : Int) * 1099511627776 * (1464568416401 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G036082P08LogUp - q11EdgeS002G036082P08LogDown) / q11EdgeS002G036082P08LogDown) = N3.frac (1) (1464568416401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((231758777520732860435251325506557943031255665564869689900408562083221894825334053184851532485350002754417712292443061998195624719000961000 : Int) * 101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 - (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * 808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407) * (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) = (2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875 : Int) * 808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 * 101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) = N3.frac (2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875) (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G036082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875 : Int) * 1 + (0 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) * (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) = (2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogK : Rat) * L2.lo)) = N3.frac (2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875) (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((231758777520732860435251325506557943031255665564869689900408562083221894825334053184851532485350002754417712292443061998195624719000961000 : Int) * 101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 + (2044963577868261184970699070849485040202107867398733368657555569711576029913378476857958465786626616341772845523285401115988861420191824436187744140625 : Int) * 808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407) * (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) = (2239220867209739144432594904255336979270963173129160460423061693514281524841703507785942400464116166373538912024533896795212296135823970372815894116351025677644125 : Int) * 808382374009888991973900741759889020996698717235386434842350848075758048224840595559137304621843346999867932161090642580027341447167833407 * 101434770664391829909469292591584323108499368594378437473830563039279241703599929307133465043216059088817429846328515273949574227234242905188259767822986610999296 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) = N3.frac (2239220867209739144432594904255336979270963173129160460423061693514281524841703507785942400464116166373538912024533896795212296135823970372815894116351025677644125) (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464568416401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2239220867209739144432594904255336979270963173129160460423061693514281524841703507785942400464116166373538912024533896795212296135823970372815894116351025677644125 : Int) * 1464568416401 + (1 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) * (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) = (2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 * 1464568416401 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogUp - q11EdgeS002G036082P08LogDown) / q11EdgeS002G036082P08LogDown)) = N3.frac (2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117) (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G036082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117 : Int) * 1 + (0 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) * (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Int) = (2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogUp - q11EdgeS002G036082P08LogDown) / q11EdgeS002G036082P08LogDown)) + ((q11EdgeS002G036082P08LogK : Rat) * L2.hi)) = N3.frac (2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117) (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315223932260 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 ≤ (2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995425447805767445158597476820874025792097139064284419234976066132468256450117943290067660978777126237507790560144338014116333910382151471210026720928234293166080 rfl
  have hInt114 : (2239220866894814753440882681769849322360142476938035848843656754741017967106120799179282115027990562642398413107900878584626344363961685714106353153178113079987875 : Int) * 1099511627776 < ((315223932260 : Int)+1) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5815051893352403457870538052731118853562354242702855266249977287892033354727076613359209147348859423601434307607151338080000881586654552228285975401441734753779711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogK : Rat) * L2.lo))) = N3.frac (315223932260) 1099511627776 := root129_rdn_cert (315223932260 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315223932306 : Int)-1) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 < (2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2650620805722602009855799341199073475932198352569900721152039946275629562334247394354721634953082102249422767374501487288576078051481270700060850972934873632735231 rfl
  have hInt118 : (2239220867215072099352073145946654703694247189507687607914120078827412940099165132639755363606884280381589200904046901572097079619071856444062861652437412249121117 : Int) * 1099511627776 ≤ (315223932306 : Int) * 7810477341158170903029135529551992879354451381767139685484953354024501611177194556649276808327636549838942098167295676094117215497036703699496002122369969046945792 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5159856535435568893173336188352919403422253029197238964332913407748872048842947162294555173374554447589519330792794188805541137445555432999435151149435095414210560 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogUp - q11EdgeS002G036082P08LogDown) / q11EdgeS002G036082P08LogDown)) + ((q11EdgeS002G036082P08LogK : Rat) * L2.hi))) = N3.frac (315223932306) 1099511627776 := root129_rup_cert (315223932306 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G036082P08LogPositive.lo = N3.frac (78805983065) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G036082P08LogPositive.hi = N3.frac (157611966153) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315223932260 : Int) * 274877906944 = (78805983065 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogK : Rat) * L2.lo))) = q11EdgeS002G036082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315223932306 : Int) * 549755813888 = (157611966153 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P08LogY * q11EdgeS002G036082P08LogP6) / ((1 : Rat) - (q11EdgeS002G036082P08LogY ^ 2))))) + ((q11EdgeS002G036082P08LogUp - q11EdgeS002G036082P08LogDown) / q11EdgeS002G036082P08LogDown)) + ((q11EdgeS002G036082P08LogK : Rat) * L2.hi))) = q11EdgeS002G036082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G036082P08LogValue : QI := ⟨((78805983065 : Rat) / 274877906944), ((157611966153 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082P08LogValue_exact : logI q11EdgeS002G036082P08LogArgument = q11EdgeS002G036082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P08LogArgument q11EdgeS002G036082P08LogK q11EdgeS002G036082P08LogPositive q11EdgeS002G036082P08LogValue q11EdgeS002G036082P08LogK_exact q11EdgeS002G036082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P08LogArgument = N3.frac (33837174200668574118990776711093641356550801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (33837174200668574118990776711093641356550801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33837174200668574118990776711093641356550800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P08LogPositive.lo = N3.frac (78805983065) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G036082P08LogPositive.hi = N3.frac (157611966153) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G036082P08LogValue.lo = N3.frac (78805983065) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G036082P08LogValue.hi = N3.frac (157611966153) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (78805983065 : Int) * 274877906944 = (78805983065 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G036082P08LogPositive.lo = q11EdgeS002G036082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157611966153 : Int) * 549755813888 = (157611966153 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G036082P08LogPositive.hi = q11EdgeS002G036082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P08AtanMagnitude : Rat := ((817971956431558900657 : Rat) / 146548469850000000000)
def q11EdgeS002G036082P08AtanReduced : Rat := ((146548469850000000000 : Rat) / 817971956431558900657)
def q11EdgeS002G036082P08AtanRatio : Rat := ((-231778077031558900657 : Rat) / 3418436295576235602628)
def q11EdgeS002G036082P08AtanDown : Rat := ((-18637373109 : Rat) / 274877906944)
def q11EdgeS002G036082P08AtanUp : Rat := ((-74549492435 : Rat) / 1099511627776)
def q11EdgeS002G036082P08AtanIndex : Nat := 1
theorem q11EdgeS002G036082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P08AtanArgument = q11EdgeS002G036082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P08AtanArgument = N3.frac (817971956431558900657) (146548469850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146548469850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146548469849999999999 rfl
  have hInt5 : (0 : Int) * 146548469850000000000 ≤ (817971956431558900657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 817971956431558900657 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P08AtanMagnitude = N3.frac (817971956431558900657) (146548469850000000000) := rfl
  have hInt8 : (146548469850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146548469850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (817971956431558900657 : Int) * 146548469850000000000 = (817971956431558900657 : Int) * 146548469850000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P08AtanArgument = q11EdgeS002G036082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P08AtanMagnitude = q11EdgeS002G036082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P08AtanMagnitude = N3.frac (817971956431558900657) (146548469850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146548469850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146548469849999999999 rfl
  have hInt5 : (1 : Int) * 146548469850000000000 < (817971956431558900657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671423486581558900656 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (146548469850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 146548469850000000000 * (817971956431558900657 : Int) = (146548469850000000000 : Int) * 1 * (817971956431558900657 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P08AtanMagnitude) = N3.frac (146548469850000000000) (817971956431558900657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P08AtanReduced = N3.frac (146548469850000000000) (817971956431558900657) := rfl
  have hInt14 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (146548469850000000000 : Int) * 817971956431558900657 = (146548469850000000000 : Int) * 817971956431558900657 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P08AtanMagnitude) = q11EdgeS002G036082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P08AtanIndex_exact : atIdx q11EdgeS002G036082P08AtanReduced = q11EdgeS002G036082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P08AtanReduced = N3.frac (146548469850000000000) (817971956431558900657) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (817971956431558900657 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817971956431558900656 rfl
  have hInt12 : (1 : Int) * 817971956431558900657 ≤ (146548469850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354415802368441099343 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G036082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (817971956431558900657 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817971956431558900656 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (146548469850000000000 : Int) * 8 < (3 : Int) * 817971956431558900657 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281528110494676701970 rfl
  have hBridge25 : q11EdgeS002G036082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G036082P08AtanIndex]
theorem q11EdgeS002G036082P08AtanRatio_exact : (q11EdgeS002G036082P08AtanReduced - (q11EdgeS002G036082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P08AtanReduced * ((q11EdgeS002G036082P08AtanIndex : Rat) / 4)) = q11EdgeS002G036082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P08AtanReduced = N3.frac (146548469850000000000) (817971956431558900657) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G036082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G036082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3271887825726235602628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((146548469850000000000 : Int) * 4 - (1 : Int) * 817971956431558900657) * (3271887825726235602628 : Int) = (-231778077031558900657 : Int) * 817971956431558900657 * 4 := rfl
  have hBridge16 : (q11EdgeS002G036082P08AtanReduced - ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-231778077031558900657) (3271887825726235602628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146548469850000000000 : Int) * (1 : Int) * (817971956431558900657 : Int) = (36637117462500000000 : Int) * 817971956431558900657 * 4 := rfl
  have hBridge22 : (q11EdgeS002G036082P08AtanReduced * ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (36637117462500000000) (817971956431558900657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 817971956431558900657 + (36637117462500000000 : Int) * 1) * (817971956431558900657 : Int) = (854609073894058900657 : Int) * 1 * 817971956431558900657 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P08AtanReduced * ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (854609073894058900657) (817971956431558900657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3271887825726235602628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (817971956431558900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3418436295576235602628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (854609073894058900657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-231778077031558900657 : Int) * 817971956431558900657 * (3418436295576235602628 : Int) = (-231778077031558900657 : Int) * 3271887825726235602628 * (854609073894058900657 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P08AtanReduced - ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P08AtanReduced * ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-231778077031558900657) (3418436295576235602628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P08AtanRatio = N3.frac (-231778077031558900657) (3418436295576235602628) := rfl
  have hInt35 : (3418436295576235602628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3418436295576235602628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-231778077031558900657 : Int) * 3418436295576235602628 = (-231778077031558900657 : Int) * 3418436295576235602628 := rfl
  have hBridge38 : ((q11EdgeS002G036082P08AtanReduced - ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P08AtanReduced * ((q11EdgeS002G036082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P08AtanDown_exact : rdn q11EdgeS002G036082P08AtanRatio = q11EdgeS002G036082P08AtanDown := by
  have hBridge1 : q11EdgeS002G036082P08AtanRatio = N3.frac (-231778077031558900657) (3418436295576235602628) := rfl
  have hInt2 : 0 < (3418436295576235602628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-74549492436 : Int) * 3418436295576235602628 ≤ (-231778077031558900657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247991335270841872976 rfl
  have hInt4 : (-231778077031558900657 : Int) * 1099511627776 < ((-74549492436 : Int)+1) * 3418436295576235602628 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3170444960305393729651 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P08AtanRatio) = N3.frac (-74549492436) 1099511627776 := root129_rdn_cert (-74549492436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-74549492436 : Int) * 274877906944 = (-18637373109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P08AtanRatio) = q11EdgeS002G036082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P08AtanUp_exact : rup q11EdgeS002G036082P08AtanRatio = q11EdgeS002G036082P08AtanUp := by
  have hBridge1 : q11EdgeS002G036082P08AtanRatio = N3.frac (-231778077031558900657) (3418436295576235602628) := rfl
  have hInt2 : 0 < (3418436295576235602628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-74549492435 : Int)-1) * 3418436295576235602628 < (-231778077031558900657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247991335270841872975 rfl
  have hInt4 : (-231778077031558900657 : Int) * 1099511627776 ≤ (-74549492435 : Int) * 3418436295576235602628 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3170444960305393729652 rfl
  have hBridge5 : (rup q11EdgeS002G036082P08AtanRatio) = N3.frac (-74549492435) 1099511627776 := root129_rup_cert (-74549492435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P08AtanUp = N3.frac (-74549492435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-74549492435 : Int) * 1099511627776 = (-74549492435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P08AtanRatio) = q11EdgeS002G036082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P08AtanH0 : Rat := ((946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G036082P08AtanH1 : Rat := ((12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G036082P08AtanH2 : Rat := ((33105976288726567974992942626052874210387015643728209490442264951710437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G036082P08AtanH3 : Rat := ((62575201207087001394920462363593643862776686935 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G036082P08AtanH4 : Rat := ((828010335897420870677567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G036082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P08AtanP1 : Rat := ((347351676404076325881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G036082P08AtanP2 : Rat := ((120653187100722154216652730249488110426161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G036082P08AtanP3 : Rat := ((41909086802930517626977463719820100203900641737832346023772841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G036082P08AtanP4 : Rat := ((14557191557561866825634233103747266651405710933797048256570805383076305073033197921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G036082P08AtanP5 : Rat := ((5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G036082P08AtanP6 : Rat := ((1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G036082P08AtanH6_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 6 0 = q11EdgeS002G036082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P08AtanH5_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 5 1 = q11EdgeS002G036082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-347351676404076325881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH6)) = q11EdgeS002G036082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P08AtanDown ^ 2) 5 0 q11EdgeS002G036082P08AtanH6 q11EdgeS002G036082P08AtanH5 q11EdgeS002G036082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_503b241a2895bf89 : q11EdgeS002G036082P08AtanH4 = N3.frac (828010335897420870677567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanH4_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 4 2 = q11EdgeS002G036082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH4 = N3.frac (828010335897420870677567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_503b241a2895bf89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-347351676404076325881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-347351676404076325881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH5) = N3.frac (-347351676404076325881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-347351676404076325881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828010335897420870677567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH5)) = N3.frac (828010335897420870677567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828010335897420870677567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828010335897420870677567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH5)) = q11EdgeS002G036082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P08AtanDown ^ 2) 4 1 q11EdgeS002G036082P08AtanH5 q11EdgeS002G036082P08AtanH4 q11EdgeS002G036082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e6aa74a17d5be1d : q11EdgeS002G036082P08AtanH3 = N3.frac (62575201207087001394920462363593643862776686935) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanH3_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 3 3 = q11EdgeS002G036082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH3 = N3.frac (62575201207087001394920462363593643862776686935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e6aa74a17d5be1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P08AtanH4 = N3.frac (828010335897420870677567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_503b241a2895bf89
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-347351676404076325881 : Int) * (828010335897420870677567 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-31956753139319053092017184597734591152023503 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH4) = N3.frac (-31956753139319053092017184597734591152023503) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-31956753139319053092017184597734591152023503 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62575201207087001394920462363593643862776686935 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH4)) = N3.frac (62575201207087001394920462363593643862776686935) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62575201207087001394920462363593643862776686935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62575201207087001394920462363593643862776686935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH4)) = q11EdgeS002G036082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P08AtanDown ^ 2) 3 2 q11EdgeS002G036082P08AtanH4 q11EdgeS002G036082P08AtanH3 q11EdgeS002G036082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a51fbd2646c8a79c : q11EdgeS002G036082P08AtanH2 = N3.frac (33105976288726567974992942626052874210387015643728209490442264951710437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanH2_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 2 4 = q11EdgeS002G036082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH2 = N3.frac (33105976288726567974992942626052874210387015643728209490442264951710437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a51fbd2646c8a79c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P08AtanH3 = N3.frac (62575201207087001394920462363593643862776686935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e6aa74a17d5be1d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-347351676404076325881 : Int) * (62575201207087001394920462363593643862776686935 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-21735601040604050407363992231062155906789256968355161255476575064735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH3) = N3.frac (-21735601040604050407363992231062155906789256968355161255476575064735) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-21735601040604050407363992231062155906789256968355161255476575064735 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33105976288726567974992942626052874210387015643728209490442264951710437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH3)) = N3.frac (33105976288726567974992942626052874210387015643728209490442264951710437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33105976288726567974992942626052874210387015643728209490442264951710437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33105976288726567974992942626052874210387015643728209490442264951710437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH3)) = q11EdgeS002G036082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P08AtanDown ^ 2) 2 3 q11EdgeS002G036082P08AtanH3 q11EdgeS002G036082P08AtanH2 q11EdgeS002G036082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a524e4028fe6f418 : q11EdgeS002G036082P08AtanH1 = N3.frac (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanH1_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 1 5 = q11EdgeS002G036082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH1 = N3.frac (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a524e4028fe6f418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P08AtanH2 = N3.frac (33105976288726567974992942626052874210387015643728209490442264951710437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a51fbd2646c8a79c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-347351676404076325881 : Int) * (33105976288726567974992942626052874210387015643728209490442264951710437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-11499416362882774555293860336897253664835183612660256743370391684065264966085503269560919997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH2) = N3.frac (-11499416362882774555293860336897253664835183612660256743370391684065264966085503269560919997) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-11499416362882774555293860336897253664835183612660256743370391684065264966085503269560919997 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH2)) = N3.frac (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH2)) = q11EdgeS002G036082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P08AtanDown ^ 2) 1 4 q11EdgeS002G036082P08AtanH2 q11EdgeS002G036082P08AtanH1 q11EdgeS002G036082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29e5d334df8b7a18 : q11EdgeS002G036082P08AtanH0 = N3.frac (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanH0_exact : hsum (-q11EdgeS002G036082P08AtanDown ^ 2) 0 6 = q11EdgeS002G036082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge8 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (-347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P08AtanH0 = N3.frac (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29e5d334df8b7a18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P08AtanH1 = N3.frac (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a524e4028fe6f418
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-347351676404076325881 : Int) * (12513643365131785967747743859591077711082539754144186533688513992970793011643897600281045076169 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1448878333600424283712688598020949940333801660840665012372679911818742978937963348972672024165002418876438437009963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH1) = N3.frac (-1448878333600424283712688598020949940333801660840665012372679911818742978937963348972672024165002418876438437009963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1448878333600424283712688598020949940333801660840665012372679911818742978937963348972672024165002418876438437009963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH1)) = N3.frac (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P08AtanDown ^ 2)) * q11EdgeS002G036082P08AtanH1)) = q11EdgeS002G036082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P08AtanDown ^ 2) 0 5 q11EdgeS002G036082P08AtanH1 q11EdgeS002G036082P08AtanH0 q11EdgeS002G036082P08AtanH1_exact hBridge33
theorem q11EdgeS002G036082P08AtanP0_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f84565748e436d91 : q11EdgeS002G036082P08AtanP1 = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanP1_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP1 = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f84565748e436d91
  have hBridge2 : q11EdgeS002G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge10 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (347351676404076325881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08AtanP0 * (q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347351676404076325881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (347351676404076325881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P08AtanP0 * (q11EdgeS002G036082P08AtanDown ^ 2)) = q11EdgeS002G036082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08AtanDown ^ 2) 0 q11EdgeS002G036082P08AtanP0 q11EdgeS002G036082P08AtanP1 q11EdgeS002G036082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_470499efe0cdcc77 : q11EdgeS002G036082P08AtanP2 = N3.frac (120653187100722154216652730249488110426161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanP2_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP2 = N3.frac (120653187100722154216652730249488110426161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_470499efe0cdcc77
  have hBridge2 : q11EdgeS002G036082P08AtanP1 = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f84565748e436d91
  have hBridge3 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge10 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347351676404076325881 : Int) * (347351676404076325881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (120653187100722154216652730249488110426161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08AtanP1 * (q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (120653187100722154216652730249488110426161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120653187100722154216652730249488110426161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (120653187100722154216652730249488110426161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P08AtanP1 * (q11EdgeS002G036082P08AtanDown ^ 2)) = q11EdgeS002G036082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08AtanDown ^ 2) 1 q11EdgeS002G036082P08AtanP1 q11EdgeS002G036082P08AtanP2 q11EdgeS002G036082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c5c0ad925c01af57 : q11EdgeS002G036082P08AtanP3 = N3.frac (41909086802930517626977463719820100203900641737832346023772841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanP3_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP3 = N3.frac (41909086802930517626977463719820100203900641737832346023772841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c5c0ad925c01af57
  have hBridge2 : q11EdgeS002G036082P08AtanP2 = N3.frac (120653187100722154216652730249488110426161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_470499efe0cdcc77
  have hBridge3 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge10 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120653187100722154216652730249488110426161 : Int) * (347351676404076325881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (41909086802930517626977463719820100203900641737832346023772841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08AtanP2 * (q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (41909086802930517626977463719820100203900641737832346023772841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41909086802930517626977463719820100203900641737832346023772841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (41909086802930517626977463719820100203900641737832346023772841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P08AtanP2 * (q11EdgeS002G036082P08AtanDown ^ 2)) = q11EdgeS002G036082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08AtanDown ^ 2) 2 q11EdgeS002G036082P08AtanP2 q11EdgeS002G036082P08AtanP3 q11EdgeS002G036082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae1cbcdecdd49fc6 : q11EdgeS002G036082P08AtanP4 = N3.frac (14557191557561866825634233103747266651405710933797048256570805383076305073033197921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanP4_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP4 = N3.frac (14557191557561866825634233103747266651405710933797048256570805383076305073033197921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ae1cbcdecdd49fc6
  have hBridge2 : q11EdgeS002G036082P08AtanP3 = N3.frac (41909086802930517626977463719820100203900641737832346023772841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c5c0ad925c01af57
  have hBridge3 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge10 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41909086802930517626977463719820100203900641737832346023772841 : Int) * (347351676404076325881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (14557191557561866825634233103747266651405710933797048256570805383076305073033197921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08AtanP3 * (q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (14557191557561866825634233103747266651405710933797048256570805383076305073033197921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14557191557561866825634233103747266651405710933797048256570805383076305073033197921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (14557191557561866825634233103747266651405710933797048256570805383076305073033197921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P08AtanP3 * (q11EdgeS002G036082P08AtanDown ^ 2)) = q11EdgeS002G036082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08AtanDown ^ 2) 3 q11EdgeS002G036082P08AtanP3 q11EdgeS002G036082P08AtanP4 q11EdgeS002G036082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d1844ca52554a93 : q11EdgeS002G036082P08AtanP5 = N3.frac (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanP5_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP5 = N3.frac (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2d1844ca52554a93
  have hBridge2 : q11EdgeS002G036082P08AtanP4 = N3.frac (14557191557561866825634233103747266651405710933797048256570805383076305073033197921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ae1cbcdecdd49fc6
  have hBridge3 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge10 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14557191557561866825634233103747266651405710933797048256570805383076305073033197921 : Int) * (347351676404076325881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08AtanP4 * (q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P08AtanP4 * (q11EdgeS002G036082P08AtanDown ^ 2)) = q11EdgeS002G036082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08AtanDown ^ 2) 4 q11EdgeS002G036082P08AtanP4 q11EdgeS002G036082P08AtanP5 q11EdgeS002G036082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b949948f09fd3e3 : q11EdgeS002G036082P08AtanP6 = N3.frac (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanP6_exact : (q11EdgeS002G036082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P08AtanP6 = N3.frac (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4b949948f09fd3e3
  have hBridge2 : q11EdgeS002G036082P08AtanP5 = N3.frac (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2d1844ca52554a93
  have hBridge3 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18637373109 : Int) * (-18637373109 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (347351676404076325881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P08AtanDown ^ 2) = (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanDown) := pow_two q11EdgeS002G036082P08AtanDown
  have hBridge10 : (q11EdgeS002G036082P08AtanDown ^ 2) = N3.frac (347351676404076325881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5056464891254381395298361500814996331923980050522347433802208150519364258527953792479401584257567693401 : Int) * (347351676404076325881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P08AtanP5 * (q11EdgeS002G036082P08AtanDown ^ 2)) = N3.frac (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P08AtanP5 * (q11EdgeS002G036082P08AtanDown ^ 2)) = q11EdgeS002G036082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P08AtanDown ^ 2) 5 q11EdgeS002G036082P08AtanP5 q11EdgeS002G036082P08AtanP6 q11EdgeS002G036082P08AtanP5_exact hBridge19
def q11EdgeS002G036082P08AtanSeries : QI := ⟨((-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629 : Rat) / (5005 * 2 ^ 494)), ((-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G036082P08AtanShifted : QI := ⟨((4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299 : Rat) / (477313995361328125 * 2 ^ 494)), ((4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G036082P08AtanPositive : QI := ⟨((34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827 : Rat) / (477313995361328125 * 2 ^ 494)), ((34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G036082P08AtanValue : QI := ⟨((23940429771 : Rat) / 17179869184), ((766093752673 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5cc1e4b14a50999e : q11EdgeS002G036082P08AtanSeries.lo = N3.frac (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e23c0902d946c89 : q11EdgeS002G036082P08AtanSeries.hi = N3.frac (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanSeries_exact : atser q11EdgeS002G036082P08AtanRatio = q11EdgeS002G036082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P08AtanRatio q11EdgeS002G036082P08AtanDown q11EdgeS002G036082P08AtanUp q11EdgeS002G036082P08AtanH0 q11EdgeS002G036082P08AtanP6 q11EdgeS002G036082P08AtanSeries
    q11EdgeS002G036082P08AtanDown_exact q11EdgeS002G036082P08AtanUp_exact q11EdgeS002G036082P08AtanH0_exact q11EdgeS002G036082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P08AtanDown = N3.frac (-18637373109) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082P08AtanUp = N3.frac (-74549492435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P08AtanH0 = N3.frac (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29e5d334df8b7a18
  have hBridge7 : q11EdgeS002G036082P08AtanP6 = N3.frac (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4b949948f09fd3e3
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-18637373109 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18637373108 rfl
  have hBridge11 : q11EdgeS002G036082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-18637373109 : Int) * (946661895767141731761751713811684757244397424534734145435133130127843937147713666988183109734003280188033047579747797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-17643290959485488237328162585728557384651925500932510998596845303279676326345484857957344910124508877094239584566109124809790873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanH0) = N3.frac (-17643290959485488237328162585728557384651925500932510998596845303279676326345484857957344910124508877094239584566109124809790873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G036082P08AtanDown) = N3.frac (18637373109) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18637373109) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18637373109 : Int) * (1756371556655564875204445030917608544856311480049835863198906959517926581180838974198161725766937875526620092795119969211281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) = N3.frac (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) / (13 : Rat)) = N3.frac (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-17643290959485488237328162585728557384651925500932510998596845303279676326345484857957344910124508877094239584566109124809790873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanH0) - (((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) / (13 : Rat))) = N3.frac (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-17643290959485488237328162585728557384651925500932510998596845303279676326345484857957344910124508877094239584566109124809790873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (32734152019424894780340264696492511088493639847208800896647111285512356467536073763779964185041760362613418531118853560607236448842629 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17330161861914976373409730134792961702961357555613186769743593491097158736277258290839583423299733707084203368132875977092864792934169626475423518082299 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanH0) + (((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) / (13 : Rat))) = N3.frac (-17330161861914976373409730134792961702961357555613186769743593491097158736277258290839583423299733707084203368132875977092864792934169626475423518082299) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-74549492435 : Int) * 274877906944 - (-18637373109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G036082P08AtanUp - q11EdgeS002G036082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-17330161861914976373409730134792961702961357555613186769743593491097158736277258290839583423299733707084203368132875977092864792934169626475423518082299 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanH0) + (((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P08AtanUp - q11EdgeS002G036082P08AtanDown)) = N3.frac (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G036082P08AtanSeries.lo = N3.frac (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cc1e4b14a50999e
  have hBridge53 : q11EdgeS002G036082P08AtanSeries.hi = N3.frac (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e23c0902d946c89
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanH0) - (((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) / (13 : Rat))) = q11EdgeS002G036082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G036082P08AtanDown * q11EdgeS002G036082P08AtanH0) + (((-q11EdgeS002G036082P08AtanDown) * q11EdgeS002G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P08AtanUp - q11EdgeS002G036082P08AtanDown)) = q11EdgeS002G036082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_63da64fb0af1ad31 : q11EdgeS002G036082P08AtanShifted.lo = N3.frac (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0522be630aa24fe2 : q11EdgeS002G036082P08AtanShifted.hi = N3.frac (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanShifted_exact : atanS q11EdgeS002G036082P08AtanReduced = q11EdgeS002G036082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P08AtanReduced q11EdgeS002G036082P08AtanRatio q11EdgeS002G036082P08AtanIndex q11EdgeS002G036082P08AtanSeries q11EdgeS002G036082P08AtanShifted
    q11EdgeS002G036082P08AtanIndex_exact q11EdgeS002G036082P08AtanRatio_exact q11EdgeS002G036082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G036082P08AtanSeries.lo = N3.frac (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cc1e4b14a50999e
  have hBridge9 : q11EdgeS002G036082P08AtanSeries.hi = N3.frac (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e23c0902d946c89
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-17330161861915001578706785091961942564965173854846724909846275841873849154552948135354063426076531817656625850288355189425133754451411294047489126906629 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G036082P08AtanSeries.lo) = N3.frac (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-17330161861682155393243361335612202300818671943169028369088231770027791795675715914071099800499888189719570622812452526171945610818499822881745671472379 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G036082P08AtanSeries.hi) = N3.frac (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G036082P08AtanShifted.lo = N3.frac (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63da64fb0af1ad31
  have hBridge21 : q11EdgeS002G036082P08AtanShifted.hi = N3.frac (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0522be630aa24fe2
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G036082P08AtanSeries.lo) = q11EdgeS002G036082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G036082P08AtanSeries.hi) = q11EdgeS002G036082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G036082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4af9582934e156ea : q11EdgeS002G036082P08AtanPositive.lo = N3.frac (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c51def5c6750b213 : q11EdgeS002G036082P08AtanPositive.hi = N3.frac (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P08AtanPositive_exact : atanP q11EdgeS002G036082P08AtanMagnitude = q11EdgeS002G036082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P08AtanMagnitude q11EdgeS002G036082P08AtanReduced q11EdgeS002G036082P08AtanShifted q11EdgeS002G036082P08AtanPositive
    q11EdgeS002G036082P08AtanReduced_exact q11EdgeS002G036082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P08AtanMagnitude = N3.frac (817971956431558900657) (146548469850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146548469850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146548469849999999999 rfl
  have hInt7 : (1 : Int) * 146548469850000000000 < (817971956431558900657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671423486581558900656 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P08AtanShifted.lo = N3.frac (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63da64fb0af1ad31
  have hBridge24 : q11EdgeS002G036082P08AtanShifted.hi = N3.frac (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0522be630aa24fe2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4327943131625002994398934497712296903269396146938718542653096936598771949780173310547574972006714984662260169127583643715892772535518024456478755392192372803921017333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P08AtanShifted.hi) = N3.frac (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4327943131602797051675145043622560326854977701094341194644041966633792734052619631861027735357148118976151895587682758102206304976443845424913199632201691417235916299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P08AtanShifted.lo) = N3.frac (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P08AtanPositive.lo = N3.frac (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af9582934e156ea
  have hBridge46 : q11EdgeS002G036082P08AtanPositive.hi = N3.frac (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c51def5c6750b213
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P08AtanShifted.hi) = q11EdgeS002G036082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P08AtanShifted.lo) = q11EdgeS002G036082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P08AtanValue_exact : atanI q11EdgeS002G036082P08AtanArgument = q11EdgeS002G036082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P08AtanArgument q11EdgeS002G036082P08AtanMagnitude q11EdgeS002G036082P08AtanPositive q11EdgeS002G036082P08AtanValue
    q11EdgeS002G036082P08AtanMagnitude_exact q11EdgeS002G036082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P08AtanArgument = N3.frac (817971956431558900657) (146548469850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146548469850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146548469849999999999 rfl
  have hInt7 : (0 : Int) * 146548469850000000000 ≤ (817971956431558900657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 817971956431558900657 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P08AtanPositive.lo = N3.frac (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af9582934e156ea
  have hBridge10 : q11EdgeS002G036082P08AtanPositive.hi = N3.frac (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c51def5c6750b213
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1532187505344 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22804316515202462245646618698724851492038087699903762734813729507518966662233433529456027897146999986766224987353822151812165967412126649040813476457516167019733450752 rfl
  have hInt13 : (34019984893138026372287953753104562330324267780530148490881122471887874388167244406645336380872569753982162299080777515731653390764711576951737555444372698115746530827 : Int) * 1099511627776 < ((1532187505344 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1608732694690570751329778387392019383386496212655894468389521403301323264005514796641053424466714568944609059931553078799892029892307519643533915542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P08AtanPositive.lo) = N3.frac (1532187505344) 1099511627776 := root129_rdn_cert (1532187505344 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1532187505346 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22806959670055952452704302087806605795405464210030620209397423506321932174711772986075100789207314066143586678054054471627901365681260346625498115686837324190995972095 rfl
  have hInt17 : (34019984893160232315133808453243764071723568211805110193267300361415651889910814339885985067153331361298755979228746974123894028560212632136363401190885550345853368821 : Int) * 1099511627776 ≤ (1532187505346 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1606089539837080544272094998310265080019119702529036993805827404498357751527175340021980532406400489567247369231320758984156631623173822058849276313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS002G036082P08AtanPositive.hi) = N3.frac (1532187505346) 1099511627776 := root129_rup_cert (1532187505346 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P08AtanValue.lo = N3.frac (23940429771) (17179869184) := rfl
  have hBridge20 : q11EdgeS002G036082P08AtanValue.hi = N3.frac (766093752673) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1532187505344 : Int) * 17179869184 = (23940429771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P08AtanPositive.lo) = q11EdgeS002G036082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1532187505346 : Int) * 549755813888 = (766093752673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P08AtanPositive.hi) = q11EdgeS002G036082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P08 : EV := ⟨⟨((-189546252875 : Rat) / 274877906944), ((-47386563217 : Rat) / 68719476736)⟩, ⟨((78805983065 : Rat) / 549755813888), ((157611966153 : Rat) / 1099511627776)⟩, ⟨((23940429771 : Rat) / 17179869184), ((766093752673 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082P08AtU_exact : edge q11EdgeS002G036082P08U q11EdgeS002G036082Y = q11EdgeS002G036082P08 := by
  refine q11Edge082_exact q11EdgeS002G036082P08U q11EdgeS002G036082Y q11EdgeS002G036082P08LogArgument q11EdgeS002G036082P08AtanArgument q11EdgeS002G036082P08LogValue q11EdgeS002G036082P08AtanValue q11EdgeS002G036082P08
    q11EdgeS002G036082P08LogArgument_exact q11EdgeS002G036082P08AtanArgument_exact q11EdgeS002G036082P08LogValue_exact q11EdgeS002G036082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P08U = N3.frac (5725803695020912304599) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (5725803695020912304599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5725803695020912304599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P08LogValue.lo = N3.frac (78805983065) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G036082P08LogValue.hi = N3.frac (157611966153) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (78805983065 : Int) * (549755813888 : Int) = (78805983065 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) = N3.frac (78805983065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157611966153 : Int) * (1099511627776 : Int) = (157611966153 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) = N3.frac (157611966153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P08AtanValue.lo = N3.frac (23940429771) (17179869184) := rfl
  have hBridge37 : q11EdgeS002G036082P08AtanValue.hi = N3.frac (766093752673) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((78805983065 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470949830823 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470949830823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2770843235545753908587989565440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5725803695020912304599 : Int) * (-470949830823 : Int) * (2770843235545753908587989565440000 : Int) = (-2696566281495806937298018094854977 : Int) * 5040134484344442005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2696566281495806937298018094854977) (2770843235545753908587989565440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135295079860632515067772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (23940429771 : Int) * (135295079860632515067772928 : Int) = (38373489771000080203828125 : Int) * 1008026896868888401 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.lo) = N3.frac (38373489771000080203828125) (135295079860632515067772928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2770843235545753908587989565440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135295079860632515067772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2770843235545753908587989565440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2696566281495806937298018094854977 : Int) * 135295079860632515067772928 + (38373489771000080203828125 : Int) * 2770843235545753908587989565440000) * (2770843235545753908587989565440000 : Int) = (-1910677210985725294723618094854977 : Int) * 2770843235545753908587989565440000 * 135295079860632515067772928 := rfl
  have hBridge57 : ((q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.lo)) = N3.frac (-1910677210985725294723618094854977) (2770843235545753908587989565440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157611966153 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941899661623 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941899661623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5725803695020912304599 : Int) * (-941899661623 : Int) * (5541686471091507817175979130880000 : Int) = (-5393132562859920389610555206704177 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5393132562859920389610555206704177) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (766093752673 : Int) * (4329442555540240482168733696 : Int) = (1227951672673605440411484375 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.hi) = N3.frac (1227951672673605440411484375) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5393132562859920389610555206704177 : Int) * 4329442555540240482168733696 + (1227951672673605440411484375 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-3821354421837705425883855206704177 : Int) * 5541686471091507817175979130880000 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.hi)) = N3.frac (-3821354421837705425883855206704177) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2770843235545753908587989565440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-758185011500 : Int) * 2770843235545753908587989565440000 ≤ (-1910677210985725294723618094854977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532027657412141928842670634958848 rfl
  have hInt80 : (-1910677210985725294723618094854977 : Int) * 1099511627776 < ((-758185011500 : Int)+1) * 2770843235545753908587989565440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238815578133611979745318930481151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.lo))) = N3.frac (-758185011500) 1099511627776 := root129_rdn_cert (-758185011500 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-758185011472 : Int)-1) * 5541686471091507817175979130880000 < (-3821354421837705425883855206704177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492883092093961964658767217819647 rfl
  have hInt84 : (-3821354421837705425883855206704177 : Int) * 1099511627776 ≤ (-758185011472 : Int) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5048803378997545852517211913060352 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.hi))) = N3.frac (-758185011472) 1099511627776 := root129_rup_cert (-758185011472 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P08.g.lo = N3.frac (-189546252875) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-758185011500 : Int) * 274877906944 = (-189546252875 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.lo))) = q11EdgeS002G036082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P08.g.hi = N3.frac (-47386563217) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-758185011472 : Int) * 68719476736 = (-47386563217 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P08AtanValue.hi))) = q11EdgeS002G036082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P08.l.lo = N3.frac (78805983065) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (78805983065 : Int) * 549755813888 = (78805983065 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.lo) = q11EdgeS002G036082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P08.l.hi = N3.frac (157611966153) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157611966153 : Int) * 1099511627776 = (157611966153 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P08LogValue.hi) = q11EdgeS002G036082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P08.a.lo = N3.frac (23940429771) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23940429771 : Int) * 17179869184 = (23940429771 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS002G036082P08AtanValue.lo = q11EdgeS002G036082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P08.a.hi = N3.frac (766093752673) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (766093752673 : Int) * 549755813888 = (766093752673 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082P08AtanValue.hi = q11EdgeS002G036082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P08_exact : edge (q11EdgeS002G036082X - pinnedEdge 8) q11EdgeS002G036082Y = q11EdgeS002G036082P08 := by
  rw [q11EdgeS002G036082P08U_exact]
  exact q11EdgeS002G036082P08AtU_exact

end Li2Lean.P0.Q11Data
end
