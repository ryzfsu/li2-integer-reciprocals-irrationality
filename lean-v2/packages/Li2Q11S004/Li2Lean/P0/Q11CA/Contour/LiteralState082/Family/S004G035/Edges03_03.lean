/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082P03U : Rat := ((295034348469625551 : Rat) / 263546941473651250)
def q11EdgeS004G035082P03LogArgument : Rat := ((156933593833922714169313716652053601 : Rat) / 69456990360116157300998006626562500)
def q11EdgeS004G035082P03AtanArgument : Rat := ((295034348469625551 : Rat) / 264364004843750000)
theorem q11EdgeS004G035082P03U_exact : q11EdgeS004G035082X - pinnedEdge 3 = q11EdgeS004G035082P03U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (20 : Int) * 1054187765894605000) * (263546941473651250 : Int) = (295034348469625551 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 3) = N3.frac (295034348469625551) (263546941473651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P03U = N3.frac (295034348469625551) (263546941473651250) := rfl
  have hInt9 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (295034348469625551 : Int) * 263546941473651250 = (295034348469625551 : Int) * 263546941473651250 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 3) = q11EdgeS004G035082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P03LogArgument_exact : q11EdgeS004G035082P03U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P03LogArgument := by
  have hBridge1 : q11EdgeS004G035082P03U = N3.frac (295034348469625551) (263546941473651250) := rfl
  have hInt2 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295034348469625551 : Int) * (295034348469625551 : Int) * (69456990360116157300998006626562500 : Int) = (87045266776896440707399654152053601 : Int) * 263546941473651250 * 263546941473651250 := rfl
  have hBridge6 : (q11EdgeS004G035082P03U * q11EdgeS004G035082P03U) = N3.frac (87045266776896440707399654152053601) (69456990360116157300998006626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03U ^ 2) = (q11EdgeS004G035082P03U * q11EdgeS004G035082P03U) := pow_two q11EdgeS004G035082P03U
  have hBridge8 : (q11EdgeS004G035082P03U ^ 2) = N3.frac (87045266776896440707399654152053601) (69456990360116157300998006626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((87045266776896440707399654152053601 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 69456990360116157300998006626562500) * (69456990360116157300998006626562500 : Int) = (156933593833922714169313716652053601 : Int) * 69456990360116157300998006626562500 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P03U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (156933593833922714169313716652053601) (69456990360116157300998006626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P03LogArgument = N3.frac (156933593833922714169313716652053601) (69456990360116157300998006626562500) := rfl
  have hInt23 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156933593833922714169313716652053601 : Int) * 69456990360116157300998006626562500 = (156933593833922714169313716652053601 : Int) * 69456990360116157300998006626562500 := rfl
  have hBridge26 : ((q11EdgeS004G035082P03U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P03AtanArgument_exact : q11EdgeS004G035082P03U / q11EdgeS004G035082Y = q11EdgeS004G035082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P03U = N3.frac (295034348469625551) (263546941473651250) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295034348469625551 : Int) * 210837553178921 * (264364004843750000 : Int) = (295034348469625551 : Int) * 263546941473651250 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P03U / q11EdgeS004G035082Y) = N3.frac (295034348469625551) (264364004843750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P03AtanArgument = N3.frac (295034348469625551) (264364004843750000) := rfl
  have hInt10 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (295034348469625551 : Int) * 264364004843750000 = (295034348469625551 : Int) * 264364004843750000 := rfl
  have hBridge13 : (q11EdgeS004G035082P03U / q11EdgeS004G035082Y) = q11EdgeS004G035082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P03LogK : Int := 1
def q11EdgeS004G035082P03LogDown : Rat := ((1242137834611 : Rat) / 1099511627776)
def q11EdgeS004G035082P03LogUp : Rat := ((310534458653 : Rat) / 274877906944)
def q11EdgeS004G035082P03LogY : Rat := ((142626206835 : Rat) / 2341649462387)
theorem q11EdgeS004G035082P03LogK_exact : logRed q11EdgeS004G035082P03LogArgument = q11EdgeS004G035082P03LogK := by
  have hBridge1 : q11EdgeS004G035082P03LogArgument = N3.frac (156933593833922714169313716652053601) (69456990360116157300998006626562500) := rfl
  have hInt2 : (69456990360116157300998006626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22321647498183613866495331680406099 : Int) * 156933593833922714169313716652053601 + (50434324090659980753673061334356397 : Int) * 69456990360116157300998006626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P03LogArgument.num = (156933593833922714169313716652053601 : Int) ∧ q11EdgeS004G035082P03LogArgument.den = (69456990360116157300998006626562500 : Nat) := N3.canonical hInt2 (-22321647498183613866495331680406099) (50434324090659980753673061334356397) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 156933593833922714169313716652053601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (156933593833922714169313716652053601 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 156933593833922714169313716652053601 = 116 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 115 ≤ 69456990360116157300998006626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (69456990360116157300998006626562500 : Nat) < 2 ^ (115 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 69456990360116157300998006626562500 = 115 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138913980720232314601996013253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156933593833922714169313716652053601 : Int) * 1 * (138913980720232314601996013253125000 : Int) = (156933593833922714169313716652053601 : Int) * 69456990360116157300998006626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P03LogArgument / pow2z (1 : Int)) = N3.frac (156933593833922714169313716652053601) (138913980720232314601996013253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (138913980720232314601996013253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138913980720232314601996013253124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (156933593833922714169313716652053601 : Int) * 3 ≤ (4 : Int) * 138913980720232314601996013253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84855141379161115900042903056339197 rfl
  have hBridge42 : (q11EdgeS004G035082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (138913980720232314601996013253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138913980720232314601996013253124999 rfl
  have hInt45 : (2 : Int) * 138913980720232314601996013253125000 ≤ (156933593833922714169313716652053601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192972820061303513303949123449910803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (116 : Int) - 115 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 156933593833922714169313716652053601 : Int) - (Nat.log2 69456990360116157300998006626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G035082P03LogDown_exact : rdn (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK) = q11EdgeS004G035082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogArgument = N3.frac (156933593833922714169313716652053601) (69456990360116157300998006626562500) := rfl
  have hInt10 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138913980720232314601996013253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156933593833922714169313716652053601 : Int) * 1 * (138913980720232314601996013253125000 : Int) = (156933593833922714169313716652053601 : Int) * 69456990360116157300998006626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK) = N3.frac (156933593833922714169313716652053601) (138913980720232314601996013253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138913980720232314601996013253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1242137834611 : Int) * 138913980720232314601996013253125000 ≤ (156933593833922714169313716652053601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50430607090260064212346519803046376 rfl
  have hInt18 : (156933593833922714169313716652053601 : Int) * 1099511627776 < ((1242137834611 : Int)+1) * 138913980720232314601996013253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88483373629972250389649493450078623 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK)) = N3.frac (1242137834611) 1099511627776 := root129_rdn_cert (1242137834611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P03LogDown = N3.frac (1242137834611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1242137834611 : Int) * 1099511627776 = (1242137834611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK)) = q11EdgeS004G035082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P03LogUp_exact : rup (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK) = q11EdgeS004G035082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogArgument = N3.frac (156933593833922714169313716652053601) (69456990360116157300998006626562500) := rfl
  have hInt10 : (69456990360116157300998006626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138913980720232314601996013253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156933593833922714169313716652053601 : Int) * 1 * (138913980720232314601996013253125000 : Int) = (156933593833922714169313716652053601 : Int) * 69456990360116157300998006626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK) = N3.frac (156933593833922714169313716652053601) (138913980720232314601996013253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138913980720232314601996013253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1242137834612 : Int)-1) * 138913980720232314601996013253125000 < (156933593833922714169313716652053601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50430607090260064212346519803046375 rfl
  have hInt18 : (156933593833922714169313716652053601 : Int) * 1099511627776 ≤ (1242137834612 : Int) * 138913980720232314601996013253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88483373629972250389649493450078624 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK)) = N3.frac (1242137834612) 1099511627776 := root129_rup_cert (1242137834612 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P03LogUp = N3.frac (310534458653) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1242137834612 : Int) * 274877906944 = (310534458653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P03LogArgument / pow2z q11EdgeS004G035082P03LogK)) = q11EdgeS004G035082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P03LogY_exact : logCoordinate q11EdgeS004G035082P03LogDown = q11EdgeS004G035082P03LogY := by
  have hBridge1 : q11EdgeS004G035082P03LogDown = N3.frac (1242137834611) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1242137834611 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (142626206835 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P03LogDown - (1 : Rat)) = N3.frac (142626206835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1242137834611 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2341649462387 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P03LogDown + (1 : Rat)) = N3.frac (2341649462387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142626206835 : Int) * 1099511627776 * (2341649462387 : Int) = (142626206835 : Int) * 1099511627776 * (2341649462387 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P03LogDown - (1 : Rat)) / (q11EdgeS004G035082P03LogDown + (1 : Rat))) = N3.frac (142626206835) (2341649462387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P03LogDown = ((q11EdgeS004G035082P03LogDown - (1 : Rat)) / (q11EdgeS004G035082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P03LogDown = N3.frac (142626206835) (2341649462387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt23 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142626206835 : Int) * 2341649462387 = (142626206835 : Int) * 2341649462387 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P03LogDown = q11EdgeS004G035082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P03LogH0 : Rat := ((54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164 : Rat) / 54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339)
def q11EdgeS004G035082P03LogH1 : Rat := ((9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571 : Rat) / 29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593)
def q11EdgeS004G035082P03LogH2 : Rat := ((1818346367950305955617147453188678150760287403679465448472690872627869905824 : Rat) / 9067634119142459553781995842321575966490440089054312597678939770740786018495)
def q11EdgeS004G035082P03LogH3 : Rat := ((331692255625942725100155480218943846924512818149671 : Rat) / 2315145324840559387776135060345705756281073440496797)
def q11EdgeS004G035082P03LogH4 : Rat := ((60499624365555849211570484 : Rat) / 542848898265035286646039131)
def q11EdgeS004G035082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P03LogP1 : Rat := ((20342234876140200717225 : Rat) / 5483322204697326127737769)
def q11EdgeS004G035082P03LogP2 : Rat := ((413806519756054727215168874119310404411700625 : Rat) / 30066822400526745295793961822671503328325629097361)
def q11EdgeS004G035082P03LogP3 : Rat := ((8417749418155815454983254632131408296744383775266922731806980765625 : Rat) / 164866074893499264614218106224028653936189819800987501775980723104377927609)
def q11EdgeS004G035082P03LogP4 : Rat := ((171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625 : Rat) / 904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321)
def q11EdgeS004G035082P03LogP5 : Rat := ((3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625 : Rat) / 4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849)
def q11EdgeS004G035082P03LogP6 : Rat := ((70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625 : Rat) / 27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881)
theorem q11EdgeS004G035082P03LogH6_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 6 0 = q11EdgeS004G035082P03LogH6 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P03LogH5_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 5 1 = q11EdgeS004G035082P03LogH5 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20342234876140200717225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5483322204697326127737769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH6)) = q11EdgeS004G035082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 5 0 q11EdgeS004G035082P03LogH6 q11EdgeS004G035082P03LogH5 q11EdgeS004G035082P03LogH6_exact hBridge32
theorem q11EdgeS004G035082P03LogH4_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 4 2 = q11EdgeS004G035082P03LogH4 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH4 = N3.frac (60499624365555849211570484) (542848898265035286646039131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60316544251670587405115459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20342234876140200717225 : Int) * (1 : Int) * (60316544251670587405115459 : Int) = (20342234876140200717225 : Int) * 5483322204697326127737769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH5) = N3.frac (20342234876140200717225) (60316544251670587405115459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60316544251670587405115459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (542848898265035286646039131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60316544251670587405115459 + (20342234876140200717225 : Int) * 9) * (542848898265035286646039131 : Int) = (60499624365555849211570484 : Int) * 9 * 60316544251670587405115459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH5)) = N3.frac (60499624365555849211570484) (542848898265035286646039131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (542848898265035286646039131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (542848898265035286646039131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60499624365555849211570484 : Int) * 542848898265035286646039131 = (60499624365555849211570484 : Int) * 542848898265035286646039131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH5)) = q11EdgeS004G035082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 4 1 q11EdgeS004G035082P03LogH5 q11EdgeS004G035082P03LogH4 q11EdgeS004G035082P03LogH5_exact hBridge32
theorem q11EdgeS004G035082P03LogH3_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 3 3 = q11EdgeS004G035082P03LogH3 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH3 = N3.frac (331692255625942725100155480218943846924512818149671) (2315145324840559387776135060345705756281073440496797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P03LogH4 = N3.frac (60499624365555849211570484) (542848898265035286646039131) := rfl
  have hInt19 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542848898265035286646039131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330735046405794198253733580049386536611581920070971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20342234876140200717225 : Int) * (60499624365555849211570484 : Int) * (330735046405794198253733580049386536611581920070971 : Int) = (136744174306932406631700024222472901847271154100 : Int) * 5483322204697326127737769 * 542848898265035286646039131 := rfl
  have hBridge23 : ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH4) = N3.frac (136744174306932406631700024222472901847271154100) (330735046405794198253733580049386536611581920070971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330735046405794198253733580049386536611581920070971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2315145324840559387776135060345705756281073440496797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 330735046405794198253733580049386536611581920070971 + (136744174306932406631700024222472901847271154100 : Int) * 7) * (2315145324840559387776135060345705756281073440496797 : Int) = (331692255625942725100155480218943846924512818149671 : Int) * 7 * 330735046405794198253733580049386536611581920070971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH4)) = N3.frac (331692255625942725100155480218943846924512818149671) (2315145324840559387776135060345705756281073440496797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2315145324840559387776135060345705756281073440496797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2315145324840559387776135060345705756281073440496797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331692255625942725100155480218943846924512818149671 : Int) * 2315145324840559387776135060345705756281073440496797 = (331692255625942725100155480218943846924512818149671 : Int) * 2315145324840559387776135060345705756281073440496797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH4)) = q11EdgeS004G035082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 3 2 q11EdgeS004G035082P03LogH4 q11EdgeS004G035082P03LogH3 q11EdgeS004G035082P03LogH4_exact hBridge32
theorem q11EdgeS004G035082P03LogH2_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 2 4 = q11EdgeS004G035082P03LogH2 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH2 = N3.frac (1818346367950305955617147453188678150760287403679465448472690872627869905824) (9067634119142459553781995842321575966490440089054312597678939770740786018495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P03LogH3 = N3.frac (331692255625942725100155480218943846924512818149671) (2315145324840559387776135060345705756281073440496797) := rfl
  have hInt19 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2315145324840559387776135060345705756281073440496797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1813526823828491910756399168464315193298088017810862519535787954148157203699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20342234876140200717225 : Int) * (331692255625942725100155480218943846924512818149671 : Int) * (1813526823828491910756399168464315193298088017810862519535787954148157203699 : Int) = (963908824362808972149656944872591492439877173720585787380583695942540425 : Int) * 5483322204697326127737769 * 2315145324840559387776135060345705756281073440496797 := rfl
  have hBridge23 : ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH3) = N3.frac (963908824362808972149656944872591492439877173720585787380583695942540425) (1813526823828491910756399168464315193298088017810862519535787954148157203699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1813526823828491910756399168464315193298088017810862519535787954148157203699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9067634119142459553781995842321575966490440089054312597678939770740786018495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1813526823828491910756399168464315193298088017810862519535787954148157203699 + (963908824362808972149656944872591492439877173720585787380583695942540425 : Int) * 5) * (9067634119142459553781995842321575966490440089054312597678939770740786018495 : Int) = (1818346367950305955617147453188678150760287403679465448472690872627869905824 : Int) * 5 * 1813526823828491910756399168464315193298088017810862519535787954148157203699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH3)) = N3.frac (1818346367950305955617147453188678150760287403679465448472690872627869905824) (9067634119142459553781995842321575966490440089054312597678939770740786018495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9067634119142459553781995842321575966490440089054312597678939770740786018495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9067634119142459553781995842321575966490440089054312597678939770740786018495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1818346367950305955617147453188678150760287403679465448472690872627869905824 : Int) * 9067634119142459553781995842321575966490440089054312597678939770740786018495 = (1818346367950305955617147453188678150760287403679465448472690872627869905824 : Int) * 9067634119142459553781995842321575966490440089054312597678939770740786018495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH3)) = q11EdgeS004G035082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 2 3 q11EdgeS004G035082P03LogH3 q11EdgeS004G035082P03LogH2 q11EdgeS004G035082P03LogH3_exact hBridge32
theorem q11EdgeS004G035082P03LogH1_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 1 5 = q11EdgeS004G035082P03LogH1 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH1 = N3.frac (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571) (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P03LogH2 = N3.frac (1818346367950305955617147453188678150760287403679465448472690872627869905824) (9067634119142459553781995842321575966490440089054312597678939770740786018495) := rfl
  have hInt19 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9067634119142459553781995842321575966490440089054312597678939770740786018495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9944151901912985619693847443195228202184037328377211355571462739705979382860064422782505535788807531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20342234876140200717225 : Int) * (1818346367950305955617147453188678150760287403679465448472690872627869905824 : Int) * (9944151901912985619693847443195228202184037328377211355571462739705979382860064422782505535788807531 : Int) = (7397845780604315182035150334805003835436147825779638348800229472523601301802389359828903600923680 : Int) * 5483322204697326127737769 * 9067634119142459553781995842321575966490440089054312597678939770740786018495 := rfl
  have hBridge23 : ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH2) = N3.frac (7397845780604315182035150334805003835436147825779638348800229472523601301802389359828903600923680) (9944151901912985619693847443195228202184037328377211355571462739705979382860064422782505535788807531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9944151901912985619693847443195228202184037328377211355571462739705979382860064422782505535788807531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9944151901912985619693847443195228202184037328377211355571462739705979382860064422782505535788807531 + (7397845780604315182035150334805003835436147825779638348800229472523601301802389359828903600923680 : Int) * 3) * (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 : Int) = (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571 : Int) * 3 * 9944151901912985619693847443195228202184037328377211355571462739705979382860064422782505535788807531 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH2)) = N3.frac (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571) (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571 : Int) * 29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 = (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571 : Int) * 29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH2)) = q11EdgeS004G035082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 1 4 q11EdgeS004G035082P03LogH2 q11EdgeS004G035082P03LogH1 q11EdgeS004G035082P03LogH2_exact hBridge32
theorem q11EdgeS004G035082P03LogH0_exact : hsum (q11EdgeS004G035082P03LogY ^ 2) 0 6 = q11EdgeS004G035082P03LogH0 := by
  have hBridge1 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt2 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge6 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge8 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P03LogH0 = N3.frac (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164) (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P03LogH1 = N3.frac (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571) (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593) := rfl
  have hInt19 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20342234876140200717225 : Int) * (9966345439254798565239952894199643213690345771854550270617863428123550186765471590861992246591578571 : Int) * (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) = (67579246594023263867624853833784887546093492315205754043510064554166748047558969600105941133787004934618323524433046861825 : Int) * 5483322204697326127737769 * 29832455705738956859081542329585684606552111985131634066714388219117938148580193268347516607366422593 := rfl
  have hBridge23 : ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH1) = N3.frac (67579246594023263867624853833784887546093492315205754043510064554166748047558969600105941133787004934618323524433046861825) (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 + (67579246594023263867624853833784887546093492315205754043510064554166748047558969600105941133787004934618323524433046861825 : Int) * 1) * (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) = (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164 : Int) * 1 * 54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH1)) = N3.frac (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164) (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164 : Int) * 54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 = (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164 : Int) * 54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P03LogY ^ 2) * q11EdgeS004G035082P03LogH1)) = q11EdgeS004G035082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 0 5 q11EdgeS004G035082P03LogH1 q11EdgeS004G035082P03LogH0 q11EdgeS004G035082P03LogH1_exact hBridge32
theorem q11EdgeS004G035082P03LogP0_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P03LogP0 := by
  have hBridge1 : q11EdgeS004G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P03LogP1_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P03LogP1 := by
  have hBridge1 : q11EdgeS004G035082P03LogP1 = N3.frac (20342234876140200717225) (5483322204697326127737769) := rfl
  have hBridge2 : q11EdgeS004G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt4 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge8 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge10 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20342234876140200717225 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 1 * 5483322204697326127737769 := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogP0 * (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20342234876140200717225 : Int) * 5483322204697326127737769 = (20342234876140200717225 : Int) * 5483322204697326127737769 := rfl
  have hBridge19 : (q11EdgeS004G035082P03LogP0 * (q11EdgeS004G035082P03LogY ^ 2)) = q11EdgeS004G035082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 0 q11EdgeS004G035082P03LogP0 q11EdgeS004G035082P03LogP1 q11EdgeS004G035082P03LogP0_exact hBridge19
theorem q11EdgeS004G035082P03LogP2_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P03LogP2 := by
  have hBridge1 : q11EdgeS004G035082P03LogP2 = N3.frac (413806519756054727215168874119310404411700625) (30066822400526745295793961822671503328325629097361) := rfl
  have hBridge2 : q11EdgeS004G035082P03LogP1 = N3.frac (20342234876140200717225) (5483322204697326127737769) := rfl
  have hBridge3 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt4 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge8 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge10 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge9.trans hBridge8
  have hInt11 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30066822400526745295793961822671503328325629097361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20342234876140200717225 : Int) * (20342234876140200717225 : Int) * (30066822400526745295793961822671503328325629097361 : Int) = (413806519756054727215168874119310404411700625 : Int) * 5483322204697326127737769 * 5483322204697326127737769 := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogP1 * (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (413806519756054727215168874119310404411700625) (30066822400526745295793961822671503328325629097361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30066822400526745295793961822671503328325629097361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30066822400526745295793961822671503328325629097361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413806519756054727215168874119310404411700625 : Int) * 30066822400526745295793961822671503328325629097361 = (413806519756054727215168874119310404411700625 : Int) * 30066822400526745295793961822671503328325629097361 := rfl
  have hBridge19 : (q11EdgeS004G035082P03LogP1 * (q11EdgeS004G035082P03LogY ^ 2)) = q11EdgeS004G035082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 1 q11EdgeS004G035082P03LogP1 q11EdgeS004G035082P03LogP2 q11EdgeS004G035082P03LogP1_exact hBridge19
theorem q11EdgeS004G035082P03LogP3_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P03LogP3 := by
  have hBridge1 : q11EdgeS004G035082P03LogP3 = N3.frac (8417749418155815454983254632131408296744383775266922731806980765625) (164866074893499264614218106224028653936189819800987501775980723104377927609) := rfl
  have hBridge2 : q11EdgeS004G035082P03LogP2 = N3.frac (413806519756054727215168874119310404411700625) (30066822400526745295793961822671503328325629097361) := rfl
  have hBridge3 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt4 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge8 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge10 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge9.trans hBridge8
  have hInt11 : (30066822400526745295793961822671503328325629097361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164866074893499264614218106224028653936189819800987501775980723104377927609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413806519756054727215168874119310404411700625 : Int) * (20342234876140200717225 : Int) * (164866074893499264614218106224028653936189819800987501775980723104377927609 : Int) = (8417749418155815454983254632131408296744383775266922731806980765625 : Int) * 30066822400526745295793961822671503328325629097361 * 5483322204697326127737769 := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogP2 * (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (8417749418155815454983254632131408296744383775266922731806980765625) (164866074893499264614218106224028653936189819800987501775980723104377927609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164866074893499264614218106224028653936189819800987501775980723104377927609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164866074893499264614218106224028653936189819800987501775980723104377927609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8417749418155815454983254632131408296744383775266922731806980765625 : Int) * 164866074893499264614218106224028653936189819800987501775980723104377927609 = (8417749418155815454983254632131408296744383775266922731806980765625 : Int) * 164866074893499264614218106224028653936189819800987501775980723104377927609 := rfl
  have hBridge19 : (q11EdgeS004G035082P03LogP2 * (q11EdgeS004G035082P03LogY ^ 2)) = q11EdgeS004G035082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 2 q11EdgeS004G035082P03LogP2 q11EdgeS004G035082P03LogP3 q11EdgeS004G035082P03LogP2_exact hBridge19
theorem q11EdgeS004G035082P03LogP4_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P03LogP4 := by
  have hBridge1 : q11EdgeS004G035082P03LogP4 = N3.frac (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625) (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321) := rfl
  have hBridge2 : q11EdgeS004G035082P03LogP3 = N3.frac (8417749418155815454983254632131408296744383775266922731806980765625) (164866074893499264614218106224028653936189819800987501775980723104377927609) := rfl
  have hBridge3 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt4 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge8 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge10 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge9.trans hBridge8
  have hInt11 : (164866074893499264614218106224028653936189819800987501775980723104377927609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8417749418155815454983254632131408296744383775266922731806980765625 : Int) * (20342234876140200717225 : Int) * (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 : Int) = (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625 : Int) * 164866074893499264614218106224028653936189819800987501775980723104377927609 * 5483322204697326127737769 := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogP3 * (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625) (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625 : Int) * 904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 = (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625 : Int) * 904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 := rfl
  have hBridge19 : (q11EdgeS004G035082P03LogP3 * (q11EdgeS004G035082P03LogY ^ 2)) = q11EdgeS004G035082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 3 q11EdgeS004G035082P03LogP3 q11EdgeS004G035082P03LogP4 q11EdgeS004G035082P03LogP3_exact hBridge19
theorem q11EdgeS004G035082P03LogP5_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P03LogP5 := by
  have hBridge1 : q11EdgeS004G035082P03LogP5 = N3.frac (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625) (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849) := rfl
  have hBridge2 : q11EdgeS004G035082P03LogP4 = N3.frac (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625) (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321) := rfl
  have hBridge3 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt4 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge8 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge10 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge9.trans hBridge8
  have hInt11 : (904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171235835792618111256425942137325476068818987864016220041944234413576051961102404625390625 : Int) * (20342234876140200717225 : Int) * (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 : Int) = (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625 : Int) * 904013809264816874517622494835929836562185211670655577779223885427816307532733129343864139617164321 * 5483322204697326127737769 := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogP4 * (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625) (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625 : Int) * 4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 = (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625 : Int) * 4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 := rfl
  have hBridge19 : (q11EdgeS004G035082P03LogP4 * (q11EdgeS004G035082P03LogY ^ 2)) = q11EdgeS004G035082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 4 q11EdgeS004G035082P03LogP4 q11EdgeS004G035082P03LogP5 q11EdgeS004G035082P03LogP4_exact hBridge19
theorem q11EdgeS004G035082P03LogP6_exact : (q11EdgeS004G035082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P03LogP6 := by
  have hBridge1 : q11EdgeS004G035082P03LogP6 = N3.frac (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625) (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881) := rfl
  have hBridge2 : q11EdgeS004G035082P03LogP5 = N3.frac (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625) (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849) := rfl
  have hBridge3 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hInt4 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge8 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge10 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge9.trans hBridge8
  have hInt11 : (4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3483319590905612633142463364815736043628182372246524492324161832953880173329762420540115311928589423070791015625 : Int) * (20342234876140200717225 : Int) * (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 : Int) = (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625 : Int) * 4956998993694783733072466047742842778075529481680406392774887615886278546381399135465050516124217000652201245106730470939849 * 5483322204697326127737769 := rfl
  have hBridge15 : (q11EdgeS004G035082P03LogP5 * (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625) (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625 : Int) * 27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 = (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625 : Int) * 27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 := rfl
  have hBridge19 : (q11EdgeS004G035082P03LogP5 * (q11EdgeS004G035082P03LogY ^ 2)) = q11EdgeS004G035082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03LogY ^ 2) 5 q11EdgeS004G035082P03LogP5 q11EdgeS004G035082P03LogP6 q11EdgeS004G035082P03LogP5_exact hBridge19
def q11EdgeS004G035082P03LogPositive : QI := ⟨((896228452791 : Rat) / 1099511627776), ((896228452793 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082P03LogPositive_exact : logPos q11EdgeS004G035082P03LogArgument q11EdgeS004G035082P03LogK = q11EdgeS004G035082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P03LogArgument q11EdgeS004G035082P03LogK q11EdgeS004G035082P03LogDown q11EdgeS004G035082P03LogUp q11EdgeS004G035082P03LogY q11EdgeS004G035082P03LogH0 q11EdgeS004G035082P03LogP6 q11EdgeS004G035082P03LogPositive
    q11EdgeS004G035082P03LogDown_exact q11EdgeS004G035082P03LogUp_exact q11EdgeS004G035082P03LogY_exact q11EdgeS004G035082P03LogH0_exact q11EdgeS004G035082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P03LogDown = N3.frac (1242137834611) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P03LogUp = N3.frac (310534458653) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G035082P03LogY = N3.frac (142626206835) (2341649462387) := rfl
  have hBridge7 : q11EdgeS004G035082P03LogH0 = N3.frac (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164) (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339) := rfl
  have hBridge8 : q11EdgeS004G035082P03LogP6 = N3.frac (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625) (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1242137834611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1242137834610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2341649462387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2341649462386 rfl
  have hInt15 : (0 : Int) * 2341649462387 ≤ (142626206835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142626206835 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142626206835 : Int) * (54594568177236644327664751379005055446376917790799676074567273839303230758242949459715661618500174012108832019698468227200164 : Int) * (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) = (7786616172914062572618842342720826514605597528200385859862232881726547142408892790821857454289076681134526070171784523705326363609920940 : Int) * 2341649462387 * 54526988930642621063797126525171270558830824298484470320523763774749064010195390490115555677366387007174213696174035180338339 := rfl
  have hBridge21 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0) = N3.frac (7786616172914062572618842342720826514605597528200385859862232881726547142408892790821857454289076681134526070171784523705326363609920940) (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7786616172914062572618842342720826514605597528200385859862232881726547142408892790821857454289076681134526070171784523705326363609920940 : Int) * (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) = (15573232345828125145237684685441653029211195056400771719724465763453094284817785581643714908578153362269052140343569047410652727219841880 : Int) * 1 * 127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) = N3.frac (15573232345828125145237684685441653029211195056400771719724465763453094284817785581643714908578153362269052140343569047410652727219841880) (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (63647958747456239961597381083945075939853725351670566985358985554874360557027111110635746176931185649795706898513265437973463732061406549804588768909188252834947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142626206835 : Int) * (70858505266862569635025672214751571229653922052484620057356823804119883857610722800552852463173946822091956850051409799838711181640625 : Int) * (63647958747456239961597381083945075939853725351670566985358985554874360557027111110635746176931185649795706898513265437973463732061406549804588768909188252834947 : Int) = (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * 2341649462387 * 27180822650788908556007463371889685346479249045937302465718606989623479200339348084758050121905829580831663714972984961776878691441714385949644456881 := rfl
  have hBridge31 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) = N3.frac (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875) (63647958747456239961597381083945075939853725351670566985358985554874360557027111110635746176931185649795706898513265437973463732061406549804588768909188252834947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2341649462387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (142626206835 : Int) * (142626206835 : Int) * (5483322204697326127737769 : Int) = (20342234876140200717225 : Int) * 2341649462387 * 2341649462387 := rfl
  have hBridge36 : (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) = N3.frac (20342234876140200717225) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082P03LogY ^ 2) = (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogY) := pow_two q11EdgeS004G035082P03LogY
  have hBridge38 : (q11EdgeS004G035082P03LogY ^ 2) = N3.frac (20342234876140200717225) (5483322204697326127737769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5483322204697326127737769 - (20342234876140200717225 : Int) * 1) * (5483322204697326127737769 : Int) = (5462979969821185927020544 : Int) * 1 * 5483322204697326127737769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2)) = N3.frac (5462979969821185927020544) (5483322204697326127737769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (63647958747456239961597381083945075939853725351670566985358985554874360557027111110635746176931185649795706898513265437973463732061406549804588768909188252834947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5483322204697326127737769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (63411835157068192441830640881195700618423570181354028193029776916193355502649323188970615014104708307991614405603331934144885096097768363472099285662150030262272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5462979969821185927020544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * 5483322204697326127737769 * (63411835157068192441830640881195700618423570181354028193029776916193355502649323188970615014104708307991614405603331934144885096097768363472099285662150030262272 : Int) = (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * 63647958747456239961597381083945075939853725351670566985358985554874360557027111110635746176931185649795706898513265437973463732061406549804588768909188252834947 * (5462979969821185927020544 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))) = N3.frac (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875) (63411835157068192441830640881195700618423570181354028193029776916193355502649323188970615014104708307991614405603331934144885096097768363472099285662150030262272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (63411835157068192441830640881195700618423570181354028193029776916193355502649323188970615014104708307991614405603331934144885096097768363472099285662150030262272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * (31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 : Int) = (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * 1 * 63411835157068192441830640881195700618423570181354028193029776916193355502649323188970615014104708307991614405603331934144885096097768363472099285662150030262272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2)))) = N3.frac (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875) (31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G035082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G035082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((310534458653 : Int) * 1099511627776 - (1242137834611 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G035082P03LogUp - q11EdgeS004G035082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1242137834611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1242137834611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1242137834611 : Int) = (1 : Int) * 1099511627776 * (1242137834611 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082P03LogUp - q11EdgeS004G035082P03LogDown) / q11EdgeS004G035082P03LogDown) = N3.frac (1) (1242137834611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15573232345828125145237684685441653029211195056400771719724465763453094284817785581643714908578153362269052140343569047410652727219841880 : Int) * 31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 - (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * 127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193) * (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) = (42538128185315112643858828282686252444398556155754554115587125839162676176286409276103869814711841722982330534817040895201079271335430224325528120791218820400735 : Int) * 127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 * 31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) = N3.frac (42538128185315112643858828282686252444398556155754554115587125839162676176286409276103869814711841722982330534817040895201079271335430224325528120791218820400735) (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((42538128185315112643858828282686252444398556155754554115587125839162676176286409276103869814711841722982330534817040895201079271335430224325528120791218820400735 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496) * (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 : Int) = (135557017006021118824233992790987138205024027946584034086897194334249133655146690891986422712199934998076277682242992041296814474829933959314848589117496140878146515786667322091 : Int) * 348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogK : Rat) * L2.lo)) = N3.frac (135557017006021118824233992790987138205024027946584034086897194334249133655146690891986422712199934998076277682242992041296814474829933959314848589117496140878146515786667322091) (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15573232345828125145237684685441653029211195056400771719724465763453094284817785581643714908578153362269052140343569047410652727219841880 : Int) * 31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 + (10106279828210477728284761985836070136341855572126639145956963915285054080211764639065501587761886560030978385085327454495141970632503035888671875 : Int) * 127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193) * (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) = (42538128185315334982015048913196274709162244549297553636409712625223887229492545547293634473533901164017261296321361576725551148539429117448882035858008371181985 : Int) * 127683094315021193644469103356502723127183920773830216344922929015398931505305486428004623389410765759374079413695381638827696112114555193 * 31705917578534096220915320440597850309211785090677014096514888458096677751324661594485307507052354153995807202801665967072442548048884181736049642831075015131136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) = N3.frac (42538128185315334982015048913196274709162244549297553636409712625223887229492545547293634473533901164017261296321361576725551148539429117448882035858008371181985) (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1242137834611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((42538128185315334982015048913196274709162244549297553636409712625223887229492545547293634473533901164017261296321361576725551148539429117448882035858008371181985 : Int) * 1242137834611 + (1 : Int) * 348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496) * (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) = (42538128185596113075754619881900212168463939537977846904019648390655208131002519507592453604259098842606351043084537654299658550085671082802127918205283618863521 : Int) * 348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 * 1242137834611 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogUp - q11EdgeS004G035082P03LogDown) / q11EdgeS004G035082P03LogDown)) = N3.frac (42538128185596113075754619881900212168463939537977846904019648390655208131002519507592453604259098842606351043084537654299658550085671082802127918205283618863521) (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((42538128185596113075754619881900212168463939537977846904019648390655208131002519507592453604259098842606351043084537654299658550085671082802127918205283618863521 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496) * (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 : Int) = (135557017006155110271799336978045508214682580072071299264544714488958939672916396666545275501512215842365751640661395979014506448507120536212658888725060363434204706166354547989 : Int) * 348765093363875058430068524846576353401329635997447155061663773039063455264571277539338382577575895693953879230818325637796868028537725999096546071141825166442496 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogUp - q11EdgeS004G035082P03LogDown) / q11EdgeS004G035082P03LogDown)) + ((q11EdgeS004G035082P03LogK : Rat) * L2.hi)) = N3.frac (135557017006155110271799336978045508214682580072071299264544714488958939672916396666545275501512215842365751640661395979014506448507120536212658888725060363434204706166354547989) (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (896228452791 : Int) * 166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 ≤ (135557017006021118824233992790987138205024027946584034086897194334249133655146690891986422712199934998076277682242992041296814474829933959314848589117496140878146515786667322091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86411115432299251037302145431768946497873978831288191041625243466930751369419190871595094734617056787482100421385212518640788941981799890328111491160852070421468470462293999616 rfl
  have hInt114 : (135557017006021118824233992790987138205024027946584034086897194334249133655146690891986422712199934998076277682242992041296814474829933959314848589117496140878146515786667322091 : Int) * 1099511627776 < ((896228452791 : Int)+1) * 166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79893040567778501281112792944932576997480500003554087945145278192473743519158879549308293564169056805597408946947805611564779385224681089160521698584967577578531529537706000383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogK : Rat) * L2.lo))) = N3.frac (896228452791) 1099511627776 := root129_rdn_cert (896228452791 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((896228452793 : Int)-1) * 166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 < (135557017006155110271799336978045508214682580072071299264544714488958939672916396666545275501512215842365751640661395979014506448507120536212658888725060363434204706166354547989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67432114052855637957135049500042912456367052630232607729600889314695833766632239138595593127814049357784043088919818720008778135744117842410670646486508736968273703326097342463 rfl
  have hInt118 : (135557017006155110271799336978045508214682580072071299264544714488958939672916396666545275501512215842365751640661395979014506448507120536212658888725060363434204706166354547989 : Int) * 1099511627776 ≤ (896228452793 : Int) * 166304156000077752318414938376701523495354478834842278986770521659404494888578070420903388298786113593079509368333018130205568327206480979488633189745819648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98872041947222114361279888876658611038987426204609671257169632344708661121945831282307795170972064235295466279413199410196790191462363137077962543259310911031726296673902657536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogUp - q11EdgeS004G035082P03LogDown) / q11EdgeS004G035082P03LogDown)) + ((q11EdgeS004G035082P03LogK : Rat) * L2.hi))) = N3.frac (896228452793) 1099511627776 := root129_rup_cert (896228452793 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082P03LogPositive.lo = N3.frac (896228452791) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G035082P03LogPositive.hi = N3.frac (896228452793) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (896228452791 : Int) * 1099511627776 = (896228452791 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogK : Rat) * L2.lo))) = q11EdgeS004G035082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (896228452793 : Int) * 1099511627776 = (896228452793 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P03LogY * q11EdgeS004G035082P03LogP6) / ((1 : Rat) - (q11EdgeS004G035082P03LogY ^ 2))))) + ((q11EdgeS004G035082P03LogUp - q11EdgeS004G035082P03LogDown) / q11EdgeS004G035082P03LogDown)) + ((q11EdgeS004G035082P03LogK : Rat) * L2.hi))) = q11EdgeS004G035082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082P03LogValue : QI := ⟨((896228452791 : Rat) / 1099511627776), ((896228452793 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082P03LogValue_exact : logI q11EdgeS004G035082P03LogArgument = q11EdgeS004G035082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P03LogArgument q11EdgeS004G035082P03LogK q11EdgeS004G035082P03LogPositive q11EdgeS004G035082P03LogValue q11EdgeS004G035082P03LogK_exact q11EdgeS004G035082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P03LogArgument = N3.frac (156933593833922714169313716652053601) (69456990360116157300998006626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69456990360116157300998006626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69456990360116157300998006626562499 rfl
  have hInt7 : (0 : Int) * 69456990360116157300998006626562500 < (156933593833922714169313716652053601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156933593833922714169313716652053600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P03LogPositive.lo = N3.frac (896228452791) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082P03LogPositive.hi = N3.frac (896228452793) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G035082P03LogValue.lo = N3.frac (896228452791) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082P03LogValue.hi = N3.frac (896228452793) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (896228452791 : Int) * 1099511627776 = (896228452791 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082P03LogPositive.lo = q11EdgeS004G035082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (896228452793 : Int) * 1099511627776 = (896228452793 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G035082P03LogPositive.hi = q11EdgeS004G035082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P03AtanMagnitude : Rat := ((295034348469625551 : Rat) / 264364004843750000)
def q11EdgeS004G035082P03AtanReduced : Rat := ((264364004843750000 : Rat) / 295034348469625551)
def q11EdgeS004G035082P03AtanRatio : Rat := ((172352973966123347 : Rat) / 1973229408409752204)
def q11EdgeS004G035082P03AtanDown : Rat := ((96037540363 : Rat) / 1099511627776)
def q11EdgeS004G035082P03AtanUp : Rat := ((24009385091 : Rat) / 274877906944)
def q11EdgeS004G035082P03AtanIndex : Nat := 3
theorem q11EdgeS004G035082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P03AtanArgument = q11EdgeS004G035082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P03AtanArgument = N3.frac (295034348469625551) (264364004843750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (264364004843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264364004843749999 rfl
  have hInt5 : (0 : Int) * 264364004843750000 ≤ (295034348469625551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295034348469625551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P03AtanMagnitude = N3.frac (295034348469625551) (264364004843750000) := rfl
  have hInt8 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (295034348469625551 : Int) * 264364004843750000 = (295034348469625551 : Int) * 264364004843750000 := rfl
  have hBridge11 : q11EdgeS004G035082P03AtanArgument = q11EdgeS004G035082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P03AtanMagnitude = q11EdgeS004G035082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P03AtanMagnitude = N3.frac (295034348469625551) (264364004843750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (264364004843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264364004843749999 rfl
  have hInt5 : (1 : Int) * 264364004843750000 < (295034348469625551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30670343625875550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (264364004843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (295034348469625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (295034348469625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 264364004843750000 * (295034348469625551 : Int) = (264364004843750000 : Int) * 1 * (295034348469625551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082P03AtanMagnitude) = N3.frac (264364004843750000) (295034348469625551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082P03AtanReduced = N3.frac (264364004843750000) (295034348469625551) := rfl
  have hInt14 : (295034348469625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (295034348469625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (264364004843750000 : Int) * 295034348469625551 = (264364004843750000 : Int) * 295034348469625551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082P03AtanMagnitude) = q11EdgeS004G035082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082P03AtanIndex_exact : atIdx q11EdgeS004G035082P03AtanReduced = q11EdgeS004G035082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P03AtanReduced = N3.frac (264364004843750000) (295034348469625551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (295034348469625551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295034348469625550 rfl
  have hInt12 : (1 : Int) * 295034348469625551 ≤ (264364004843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819877690280374449 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (295034348469625551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295034348469625550 rfl
  have hInt24 : (3 : Int) * 295034348469625551 ≤ (264364004843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1229808993341123347 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (295034348469625551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295034348469625550 rfl
  have hInt36 : (5 : Int) * 295034348469625551 ≤ (264364004843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639740296401872245 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P03AtanIndex]
theorem q11EdgeS004G035082P03AtanRatio_exact : (q11EdgeS004G035082P03AtanReduced - (q11EdgeS004G035082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P03AtanReduced * ((q11EdgeS004G035082P03AtanIndex : Rat) / 4)) = q11EdgeS004G035082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P03AtanReduced = N3.frac (264364004843750000) (295034348469625551) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (295034348469625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1180137393878502204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((264364004843750000 : Int) * 4 - (3 : Int) * 295034348469625551) * (1180137393878502204 : Int) = (172352973966123347 : Int) * 295034348469625551 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P03AtanReduced - ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (172352973966123347) (1180137393878502204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (295034348469625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98344782823208517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (264364004843750000 : Int) * (3 : Int) * (98344782823208517 : Int) = (66091001210937500 : Int) * 295034348469625551 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P03AtanReduced * ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (66091001210937500) (98344782823208517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98344782823208517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98344782823208517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 98344782823208517 + (66091001210937500 : Int) * 1) * (98344782823208517 : Int) = (164435784034146017 : Int) * 1 * 98344782823208517 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P03AtanReduced * ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (164435784034146017) (98344782823208517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1180137393878502204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (98344782823208517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1973229408409752204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164435784034146017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172352973966123347 : Int) * 98344782823208517 * (1973229408409752204 : Int) = (172352973966123347 : Int) * 1180137393878502204 * (164435784034146017 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P03AtanReduced - ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P03AtanReduced * ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172352973966123347) (1973229408409752204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P03AtanRatio = N3.frac (172352973966123347) (1973229408409752204) := rfl
  have hInt35 : (1973229408409752204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1973229408409752204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172352973966123347 : Int) * 1973229408409752204 = (172352973966123347 : Int) * 1973229408409752204 := rfl
  have hBridge38 : ((q11EdgeS004G035082P03AtanReduced - ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P03AtanReduced * ((q11EdgeS004G035082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P03AtanDown_exact : rdn q11EdgeS004G035082P03AtanRatio = q11EdgeS004G035082P03AtanDown := by
  have hBridge1 : q11EdgeS004G035082P03AtanRatio = N3.frac (172352973966123347) (1973229408409752204) := rfl
  have hInt2 : 0 < (1973229408409752204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96037540363 : Int) * 1973229408409752204 ≤ (172352973966123347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1916643005889076220 rfl
  have hInt4 : (172352973966123347 : Int) * 1099511627776 < ((96037540363 : Int)+1) * 1973229408409752204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56586402520675983 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P03AtanRatio) = N3.frac (96037540363) 1099511627776 := root129_rdn_cert (96037540363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96037540363 : Int) * 1099511627776 = (96037540363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P03AtanRatio) = q11EdgeS004G035082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P03AtanUp_exact : rup q11EdgeS004G035082P03AtanRatio = q11EdgeS004G035082P03AtanUp := by
  have hBridge1 : q11EdgeS004G035082P03AtanRatio = N3.frac (172352973966123347) (1973229408409752204) := rfl
  have hInt2 : 0 < (1973229408409752204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96037540364 : Int)-1) * 1973229408409752204 < (172352973966123347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916643005889076219 rfl
  have hInt4 : (172352973966123347 : Int) * 1099511627776 ≤ (96037540364 : Int) * 1973229408409752204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56586402520675984 rfl
  have hBridge5 : (rup q11EdgeS004G035082P03AtanRatio) = N3.frac (96037540364) 1099511627776 := root129_rup_cert (96037540364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P03AtanUp = N3.frac (24009385091) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96037540364 : Int) * 274877906944 = (24009385091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P03AtanRatio) = q11EdgeS004G035082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P03AtanH0 : Rat := ((8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G035082P03AtanH1 : Rat := ((2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G035082P03AtanH2 : Rat := ((1217791893331414301617832556314031975461399537511004082015305536232089840013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082P03AtanH3 : Rat := ((143835457825469077426841950506837531056536082692879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082P03AtanH4 : Rat := ((13215175133330147234222015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P03AtanP1 : Rat := ((9223209158974854171769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P03AtanP2 : Rat := ((85067587190197636814499032377219422956589361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P03AtanP3 : Rat := ((784596149304522823952132733715928210087436586570094064758691949609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P03AtanP4 : Rat := ((7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P03AtanP5 : Rat := ((66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P03AtanP6 : Rat := ((615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P03AtanH6_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 6 0 = q11EdgeS004G035082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P03AtanH5_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 5 1 = q11EdgeS004G035082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9223209158974854171769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH6)) = q11EdgeS004G035082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P03AtanDown ^ 2) 5 0 q11EdgeS004G035082P03AtanH6 q11EdgeS004G035082P03AtanH5 q11EdgeS004G035082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a48a6f295c515ad0 : q11EdgeS004G035082P03AtanH4 = N3.frac (13215175133330147234222015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanH4_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 4 2 = q11EdgeS004G035082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH4 = N3.frac (13215175133330147234222015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a48a6f295c515ad0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9223209158974854171769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9223209158974854171769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH5) = N3.frac (-9223209158974854171769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9223209158974854171769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215175133330147234222015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH5)) = N3.frac (13215175133330147234222015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215175133330147234222015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215175133330147234222015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH5)) = q11EdgeS004G035082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P03AtanDown ^ 2) 4 1 q11EdgeS004G035082P03AtanH5 q11EdgeS004G035082P03AtanH4 q11EdgeS004G035082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d6e786197f75023 : q11EdgeS004G035082P03AtanH3 = N3.frac (143835457825469077426841950506837531056536082692879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanH3_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 3 3 = q11EdgeS004G035082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH3 = N3.frac (143835457825469077426841950506837531056536082692879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d6e786197f75023
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P03AtanH4 = N3.frac (13215175133330147234222015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a48a6f295c515ad0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9223209158974854171769 : Int) * (13215175133330147234222015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-121886324327187353617549704582069698485891294535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH4) = N3.frac (-121886324327187353617549704582069698485891294535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-121886324327187353617549704582069698485891294535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143835457825469077426841950506837531056536082692879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH4)) = N3.frac (143835457825469077426841950506837531056536082692879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143835457825469077426841950506837531056536082692879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143835457825469077426841950506837531056536082692879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH4)) = q11EdgeS004G035082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P03AtanDown ^ 2) 3 2 q11EdgeS004G035082P03AtanH4 q11EdgeS004G035082P03AtanH3 q11EdgeS004G035082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7f7417c3c516f0f : q11EdgeS004G035082P03AtanH2 = N3.frac (1217791893331414301617832556314031975461399537511004082015305536232089840013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanH2_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 2 4 = q11EdgeS004G035082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH2 = N3.frac (1217791893331414301617832556314031975461399537511004082015305536232089840013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7f7417c3c516f0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P03AtanH3 = N3.frac (143835457825469077426841950506837531056536082692879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d6e786197f75023
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9223209158974854171769 : Int) * (143835457825469077426841950506837531056536082692879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1326624512001207756678522340162111201409360604759971192593512252739132951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH3) = N3.frac (-1326624512001207756678522340162111201409360604759971192593512252739132951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1326624512001207756678522340162111201409360604759971192593512252739132951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217791893331414301617832556314031975461399537511004082015305536232089840013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH3)) = N3.frac (1217791893331414301617832556314031975461399537511004082015305536232089840013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217791893331414301617832556314031975461399537511004082015305536232089840013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217791893331414301617832556314031975461399537511004082015305536232089840013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH3)) = q11EdgeS004G035082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P03AtanDown ^ 2) 2 3 q11EdgeS004G035082P03AtanH3 q11EdgeS004G035082P03AtanH2 q11EdgeS004G035082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77dd2678f27be957 : q11EdgeS004G035082P03AtanH1 = N3.frac (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanH1_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 1 5 = q11EdgeS004G035082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH1 = N3.frac (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77dd2678f27be957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P03AtanH2 = N3.frac (1217791893331414301617832556314031975461399537511004082015305536232089840013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7f7417c3c516f0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9223209158974854171769 : Int) * (1217791893331414301617832556314031975461399537511004082015305536232089840013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11231949344299629023334365732739184153426851182779862952788838650040520652791670800999872831192997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH2) = N3.frac (-11231949344299629023334365732739184153426851182779862952788838650040520652791670800999872831192997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11231949344299629023334365732739184153426851182779862952788838650040520652791670800999872831192997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH2)) = N3.frac (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH2)) = q11EdgeS004G035082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P03AtanDown ^ 2) 1 4 q11EdgeS004G035082P03AtanH2 q11EdgeS004G035082P03AtanH1 q11EdgeS004G035082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29975128d2b5fcf5 : q11EdgeS004G035082P03AtanH0 = N3.frac (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanH0_exact : hsum (-q11EdgeS004G035082P03AtanDown ^ 2) 0 6 = q11EdgeS004G035082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge8 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (-9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P03AtanH0 = N3.frac (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29975128d2b5fcf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P03AtanH1 = N3.frac (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77dd2678f27be957
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9223209158974854171769 : Int) * (2455833077144351516142915704893093508212696872139154086336044218384623262623848164475521337580552283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22650662130031182512082996447118106978828033495628760228246797648649405548537218373562380743764754621084984064165567098627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH1) = N3.frac (-22650662130031182512082996447118106978828033495628760228246797648649405548537218373562380743764754621084984064165567098627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22650662130031182512082996447118106978828033495628760228246797648649405548537218373562380743764754621084984064165567098627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH1)) = N3.frac (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P03AtanDown ^ 2)) * q11EdgeS004G035082P03AtanH1)) = q11EdgeS004G035082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P03AtanDown ^ 2) 0 5 q11EdgeS004G035082P03AtanH1 q11EdgeS004G035082P03AtanH0 q11EdgeS004G035082P03AtanH1_exact hBridge33
theorem q11EdgeS004G035082P03AtanP0_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_682a417869b27624 : q11EdgeS004G035082P03AtanP1 = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanP1_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP1 = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_682a417869b27624
  have hBridge2 : q11EdgeS004G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge10 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9223209158974854171769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03AtanP0 * (q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9223209158974854171769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9223209158974854171769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P03AtanP0 * (q11EdgeS004G035082P03AtanDown ^ 2)) = q11EdgeS004G035082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03AtanDown ^ 2) 0 q11EdgeS004G035082P03AtanP0 q11EdgeS004G035082P03AtanP1 q11EdgeS004G035082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91ac2ef6004238d5 : q11EdgeS004G035082P03AtanP2 = N3.frac (85067587190197636814499032377219422956589361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanP2_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP2 = N3.frac (85067587190197636814499032377219422956589361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ac2ef6004238d5
  have hBridge2 : q11EdgeS004G035082P03AtanP1 = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_682a417869b27624
  have hBridge3 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge10 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9223209158974854171769 : Int) * (9223209158974854171769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (85067587190197636814499032377219422956589361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03AtanP1 * (q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (85067587190197636814499032377219422956589361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85067587190197636814499032377219422956589361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (85067587190197636814499032377219422956589361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P03AtanP1 * (q11EdgeS004G035082P03AtanDown ^ 2)) = q11EdgeS004G035082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03AtanDown ^ 2) 1 q11EdgeS004G035082P03AtanP1 q11EdgeS004G035082P03AtanP2 q11EdgeS004G035082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf3de59b1b9843b6 : q11EdgeS004G035082P03AtanP3 = N3.frac (784596149304522823952132733715928210087436586570094064758691949609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanP3_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP3 = N3.frac (784596149304522823952132733715928210087436586570094064758691949609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf3de59b1b9843b6
  have hBridge2 : q11EdgeS004G035082P03AtanP2 = N3.frac (85067587190197636814499032377219422956589361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ac2ef6004238d5
  have hBridge3 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge10 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85067587190197636814499032377219422956589361 : Int) * (9223209158974854171769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (784596149304522823952132733715928210087436586570094064758691949609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03AtanP2 * (q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (784596149304522823952132733715928210087436586570094064758691949609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (784596149304522823952132733715928210087436586570094064758691949609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (784596149304522823952132733715928210087436586570094064758691949609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P03AtanP2 * (q11EdgeS004G035082P03AtanDown ^ 2)) = q11EdgeS004G035082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03AtanDown ^ 2) 2 q11EdgeS004G035082P03AtanP2 q11EdgeS004G035082P03AtanP3 q11EdgeS004G035082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb15b3c3bf0f51bd : q11EdgeS004G035082P03AtanP4 = N3.frac (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanP4_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP4 = N3.frac (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb15b3c3bf0f51bd
  have hBridge2 : q11EdgeS004G035082P03AtanP3 = N3.frac (784596149304522823952132733715928210087436586570094064758691949609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf3de59b1b9843b6
  have hBridge3 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge10 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (784596149304522823952132733715928210087436586570094064758691949609 : Int) * (9223209158974854171769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03AtanP3 * (q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P03AtanP3 * (q11EdgeS004G035082P03AtanDown ^ 2)) = q11EdgeS004G035082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03AtanDown ^ 2) 3 q11EdgeS004G035082P03AtanP3 q11EdgeS004G035082P03AtanP4 q11EdgeS004G035082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49daa2eced7c3527 : q11EdgeS004G035082P03AtanP5 = N3.frac (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanP5_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP5 = N3.frac (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49daa2eced7c3527
  have hBridge2 : q11EdgeS004G035082P03AtanP4 = N3.frac (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb15b3c3bf0f51bd
  have hBridge3 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge10 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7236494390361877069998739646149937789176788122965402011676910167699360610601889578388321 : Int) * (9223209158974854171769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03AtanP4 * (q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P03AtanP4 * (q11EdgeS004G035082P03AtanDown ^ 2)) = q11EdgeS004G035082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03AtanDown ^ 2) 4 q11EdgeS004G035082P03AtanP4 q11EdgeS004G035082P03AtanP5 q11EdgeS004G035082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9a56c870109f22b : q11EdgeS004G035082P03AtanP6 = N3.frac (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanP6_exact : (q11EdgeS004G035082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P03AtanP6 = N3.frac (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9a56c870109f22b
  have hBridge2 : q11EdgeS004G035082P03AtanP5 = N3.frac (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49daa2eced7c3527
  have hBridge3 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96037540363 : Int) * (96037540363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9223209158974854171769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P03AtanDown ^ 2) = (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanDown) := pow_two q11EdgeS004G035082P03AtanDown
  have hBridge10 : (q11EdgeS004G035082P03AtanDown ^ 2) = N3.frac (9223209158974854171769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66743701340055818271509824800093599433886987229818938669183133902203479302801394935735088312969857270317509849 : Int) * (9223209158974854171769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P03AtanP5 * (q11EdgeS004G035082P03AtanDown ^ 2)) = N3.frac (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P03AtanP5 * (q11EdgeS004G035082P03AtanDown ^ 2)) = q11EdgeS004G035082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P03AtanDown ^ 2) 5 q11EdgeS004G035082P03AtanP5 q11EdgeS004G035082P03AtanP6 q11EdgeS004G035082P03AtanP5_exact hBridge19
def q11EdgeS004G035082P03AtanSeries : QI := ⟨((13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477 : Rat) / (45045 * 2 ^ 520)), ((13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G035082P03AtanShifted : QI := ⟨((10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082P03AtanPositive : QI := ⟨((12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082P03AtanValue : QI := ⟨((923777454063 : Rat) / 1099511627776), ((923777454065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0d69a72e317971d8 : q11EdgeS004G035082P03AtanSeries.lo = N3.frac (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eebfd5aa927524e5 : q11EdgeS004G035082P03AtanSeries.hi = N3.frac (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanSeries_exact : atser q11EdgeS004G035082P03AtanRatio = q11EdgeS004G035082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P03AtanRatio q11EdgeS004G035082P03AtanDown q11EdgeS004G035082P03AtanUp q11EdgeS004G035082P03AtanH0 q11EdgeS004G035082P03AtanP6 q11EdgeS004G035082P03AtanSeries
    q11EdgeS004G035082P03AtanDown_exact q11EdgeS004G035082P03AtanUp_exact q11EdgeS004G035082P03AtanH0_exact q11EdgeS004G035082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P03AtanDown = N3.frac (96037540363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P03AtanUp = N3.frac (24009385091) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G035082P03AtanH0 = N3.frac (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29975128d2b5fcf5
  have hBridge7 : q11EdgeS004G035082P03AtanP6 = N3.frac (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9a56c870109f22b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (96037540363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96037540363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (96037540363 : Int) * (8924845165441107080645676934543318037573602538657630711729987872764694604739817521018158768371912831304319506821404497449213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (857120177809575733956914294702662015005420804389651477315717127888139866504068556288036023573459946331906194572608888256128524030084319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanH0) = N3.frac (857120177809575733956914294702662015005420804389651477315717127888139866504068556288036023573459946331906194572608888256128524030084319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (96037540363 : Int) * (615591117503485071003630756728501092980451618024895032023722034102120537769077678686289275411696258252077640076969516353505395252881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) = N3.frac (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) / (13 : Rat)) = N3.frac (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((857120177809575733956914294702662015005420804389651477315717127888139866504068556288036023573459946331906194572608888256128524030084319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanH0) - ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) / (13 : Rat))) = N3.frac (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((857120177809575733956914294702662015005420804389651477315717127888139866504068556288036023573459946331906194572608888256128524030084319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (59119856794345223299679109718861657549599738236034514976816382423574863609889063540116851102044802844179978187501746353520362973136827629535803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13470531275067019340761280521253713076313637420845343851720646461797229842558627565699221187573642997301997680153075609841614190762996188540347317504023632261267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanH0) + ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) / (13 : Rat))) = N3.frac (13470531275067019340761280521253713076313637420845343851720646461797229842558627565699221187573642997301997680153075609841614190762996188540347317504023632261267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24009385091 : Int) * 1099511627776 - (96037540363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G035082P03AtanUp - q11EdgeS004G035082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13470531275067019340761280521253713076313637420845343851720646461797229842558627565699221187573642997301997680153075609841614190762996188540347317504023632261267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanH0) + ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P03AtanUp - q11EdgeS004G035082P03AtanDown)) = N3.frac (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082P03AtanSeries.lo = N3.frac (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d69a72e317971d8
  have hBridge52 : q11EdgeS004G035082P03AtanSeries.hi = N3.frac (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eebfd5aa927524e5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanH0) - ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) / (13 : Rat))) = q11EdgeS004G035082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanH0) + ((q11EdgeS004G035082P03AtanDown * q11EdgeS004G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P03AtanUp - q11EdgeS004G035082P03AtanDown)) = q11EdgeS004G035082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2a88cb4c55eaf207 : q11EdgeS004G035082P03AtanShifted.lo = N3.frac (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92ba1fd2838a4178 : q11EdgeS004G035082P03AtanShifted.hi = N3.frac (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanShifted_exact : atanS q11EdgeS004G035082P03AtanReduced = q11EdgeS004G035082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P03AtanReduced q11EdgeS004G035082P03AtanRatio q11EdgeS004G035082P03AtanIndex q11EdgeS004G035082P03AtanSeries q11EdgeS004G035082P03AtanShifted
    q11EdgeS004G035082P03AtanIndex_exact q11EdgeS004G035082P03AtanRatio_exact q11EdgeS004G035082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P03AtanSeries.lo = N3.frac (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d69a72e317971d8
  have hBridge9 : q11EdgeS004G035082P03AtanSeries.hi = N3.frac (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eebfd5aa927524e5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13470531275066609640153695708856246300083285709558525125534670742608440505028432191894404656363309987523860509669365442592774803660766292424943479288550949146477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P03AtanSeries.lo) = N3.frac (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13470531275207638504210264391316297123529670597087789455056990087287680567804952435674357529931962185714492675993970013953977952091321642604820858315645473239187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P03AtanSeries.hi) = N3.frac (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P03AtanShifted.lo = N3.frac (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a88cb4c55eaf207
  have hBridge21 : q11EdgeS004G035082P03AtanShifted.hi = N3.frac (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92ba1fd2838a4178
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P03AtanSeries.lo) = q11EdgeS004G035082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P03AtanSeries.hi) = q11EdgeS004G035082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_26a0d59214bd8dc0 : q11EdgeS004G035082P03AtanPositive.lo = N3.frac (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b8540dee0c39450 : q11EdgeS004G035082P03AtanPositive.hi = N3.frac (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P03AtanPositive_exact : atanP q11EdgeS004G035082P03AtanMagnitude = q11EdgeS004G035082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P03AtanMagnitude q11EdgeS004G035082P03AtanReduced q11EdgeS004G035082P03AtanShifted q11EdgeS004G035082P03AtanPositive
    q11EdgeS004G035082P03AtanReduced_exact q11EdgeS004G035082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P03AtanMagnitude = N3.frac (295034348469625551) (264364004843750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (264364004843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264364004843749999 rfl
  have hInt7 : (1 : Int) * 264364004843750000 < (295034348469625551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30670343625875550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082P03AtanShifted.lo = N3.frac (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a88cb4c55eaf207
  have hBridge24 : q11EdgeS004G035082P03AtanShifted.hi = N3.frac (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92ba1fd2838a4178
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10773066093362998946604759589985779797773634656078451492987460185061463118936211660958806283725750411815016986114454249110415357565203443951168316495112760586218968266491670051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P03AtanShifted.hi) = N3.frac (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10773066093349549386037744792035002507357673891357861377606384306801163659587570547006221133015003083378684043549356232221255267633346336998022482621190589737088461889062982109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P03AtanShifted.lo) = N3.frac (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082P03AtanPositive.lo = N3.frac (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26a0d59214bd8dc0
  have hBridge46 : q11EdgeS004G035082P03AtanPositive.hi = N3.frac (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b8540dee0c39450
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P03AtanShifted.hi) = q11EdgeS004G035082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P03AtanShifted.lo) = q11EdgeS004G035082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082P03AtanValue_exact : atanI q11EdgeS004G035082P03AtanArgument = q11EdgeS004G035082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P03AtanArgument q11EdgeS004G035082P03AtanMagnitude q11EdgeS004G035082P03AtanPositive q11EdgeS004G035082P03AtanValue
    q11EdgeS004G035082P03AtanMagnitude_exact q11EdgeS004G035082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P03AtanArgument = N3.frac (295034348469625551) (264364004843750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (264364004843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264364004843749999 rfl
  have hInt7 : (0 : Int) * 264364004843750000 ≤ (295034348469625551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295034348469625551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P03AtanPositive.lo = N3.frac (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26a0d59214bd8dc0
  have hBridge10 : q11EdgeS004G035082P03AtanPositive.hi = N3.frac (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b8540dee0c39450
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (923777454063 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11403765567071032584529997782290352557592324251737780463197760112950872350943678551651331961236743091689929338300730525436846004359798056047509133692976312143018649228970819584 rfl
  have hInt13 : (12388306885097497983368209037879618659155798157853475064900322141611154035248489991649799663974136939671659839883398845299813857894528651455935455483502183557265951465654342109 : Int) * 1099511627776 < ((923777454063 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3341222426197138468944415207069567823567539844663204881029725854638162334961177980820358169645292184196239730351863814424173127751142696961209218833367879856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P03AtanPositive.lo) = N3.frac (923777454063) 1099511627776 := root129_rdn_cert (923777454063 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((923777454065 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11446725886774632309073784928118419556804272874393391248684877626208383468003715888938588704238909358066503128565361403801362945266327407455733100826246727977612876039151681535 rfl
  have hInt17 : (12388306885110947544008948775796736804839130987520864782187197340353458421318268535440329988114408550770351233102907038568404793169648730108386385017979058171440049605714751011 : Int) * 1099511627776 ≤ (923777454065 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3298262106493538744400628061241500824355591222007594095542608341380651217901140643533101426643125917819665940087232936059656186844613345552985251700097464022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G035082P03AtanPositive.hi) = N3.frac (923777454065) 1099511627776 := root129_rup_cert (923777454065 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P03AtanValue.lo = N3.frac (923777454063) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G035082P03AtanValue.hi = N3.frac (923777454065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923777454063 : Int) * 1099511627776 = (923777454063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P03AtanPositive.lo) = q11EdgeS004G035082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (923777454065 : Int) * 1099511627776 = (923777454065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P03AtanPositive.hi) = q11EdgeS004G035082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P03 : EV := ⟨⟨((98708979771 : Rat) / 549755813888), ((98708979773 : Rat) / 549755813888)⟩, ⟨((896228452791 : Rat) / 2199023255552), ((896228452793 : Rat) / 2199023255552)⟩, ⟨((923777454063 : Rat) / 1099511627776), ((923777454065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G035082P03AtU_exact : edge q11EdgeS004G035082P03U q11EdgeS004G035082Y = q11EdgeS004G035082P03 := by
  refine q11Edge082_exact q11EdgeS004G035082P03U q11EdgeS004G035082Y q11EdgeS004G035082P03LogArgument q11EdgeS004G035082P03AtanArgument q11EdgeS004G035082P03LogValue q11EdgeS004G035082P03AtanValue q11EdgeS004G035082P03
    q11EdgeS004G035082P03LogArgument_exact q11EdgeS004G035082P03AtanArgument_exact q11EdgeS004G035082P03LogValue_exact q11EdgeS004G035082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P03U = N3.frac (295034348469625551) (263546941473651250) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (263546941473651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263546941473651249 rfl
  have hInt18 : (0 : Int) * 263546941473651250 ≤ (295034348469625551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295034348469625551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P03LogValue.lo = N3.frac (896228452791) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082P03LogValue.hi = N3.frac (896228452793) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (896228452791 : Int) * (2199023255552 : Int) = (896228452791 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) = N3.frac (896228452791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (896228452793 : Int) * (2199023255552 : Int) = (896228452793 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) = N3.frac (896228452793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P03AtanValue.lo = N3.frac (923777454063) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082P03AtanValue.hi = N3.frac (923777454065) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((896228452791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1302794802761 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1302794802761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (295034348469625551 : Int) * (-1302794802761 : Int) * (579545853230160980203274240000 : Int) = (-384369215822205961914570946311 : Int) * 263546941473651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) - (1 : Rat))) = N3.frac (-384369215822205961914570946311) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (923777454063 : Int) * (28977292661508049010163712 : Int) = (24421350734045797511765625 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.lo) = N3.frac (24421350734045797511765625) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-384369215822205961914570946311 : Int) * 28977292661508049010163712 + (24421350734045797511765625 : Int) * 579545853230160980203274240000) * (579545853230160980203274240000 : Int) = (104057798858709988320741553689 : Int) * 579545853230160980203274240000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.lo)) = N3.frac (104057798858709988320741553689) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((896228452793 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1302794802759 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1302794802759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (263546941473651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (295034348469625551 : Int) * (-1302794802759 : Int) * (579545853230160980203274240000 : Int) = (-384369215821615893217631695209 : Int) * 263546941473651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) - (1 : Rat))) = N3.frac (-384369215821615893217631695209) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (194478474238309053759488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (923777454065 : Int) * (194478474238309053759488 : Int) = (163901682779185706796875 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.hi) = N3.frac (163901682779185706796875) (194478474238309053759488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (194478474238309053759488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (579545853230160980203274240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-384369215821615893217631695209 : Int) * 194478474238309053759488 + (163901682779185706796875 : Int) * 579545853230160980203274240000) * (579545853230160980203274240000 : Int) = (104057798860357513037055804791 : Int) * 579545853230160980203274240000 * 194478474238309053759488 := rfl
  have hBridge77 : ((q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.hi)) = N3.frac (104057798860357513037055804791) (579545853230160980203274240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (579545853230160980203274240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (197417959542 : Int) * 579545853230160980203274240000 ≤ (104057798858709988320741553689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202023890131437631744889585664 rfl
  have hInt80 : (104057798858709988320741553689 : Int) * 1099511627776 < ((197417959542 : Int)+1) * 579545853230160980203274240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377521963098723348458384654335 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.lo))) = N3.frac (197417959542) 1099511627776 := root129_rdn_cert (197417959542 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (579545853230160980203274240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((197417959546 : Int)-1) * 579545853230160980203274240000 < (104057798860357513037055804791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274858913076829543441488674815 rfl
  have hInt84 : (104057798860357513037055804791 : Int) * 1099511627776 ≤ (197417959546 : Int) * 579545853230160980203274240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304686940153331436761785565184 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.hi))) = N3.frac (197417959546) 1099511627776 := root129_rup_cert (197417959546 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P03.g.lo = N3.frac (98708979771) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (197417959542 : Int) * 549755813888 = (98708979771 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.lo))) = q11EdgeS004G035082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P03.g.hi = N3.frac (98708979773) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (197417959546 : Int) * 549755813888 = (98708979773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P03AtanValue.hi))) = q11EdgeS004G035082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P03.l.lo = N3.frac (896228452791) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896228452791 : Int) * 2199023255552 = (896228452791 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.lo) = q11EdgeS004G035082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P03.l.hi = N3.frac (896228452793) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (896228452793 : Int) * 2199023255552 = (896228452793 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P03LogValue.hi) = q11EdgeS004G035082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P03.a.lo = N3.frac (923777454063) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (923777454063 : Int) * 1099511627776 = (923777454063 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082P03AtanValue.lo = q11EdgeS004G035082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P03.a.hi = N3.frac (923777454065) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (923777454065 : Int) * 1099511627776 = (923777454065 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G035082P03AtanValue.hi = q11EdgeS004G035082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P03_exact : edge (q11EdgeS004G035082X - pinnedEdge 3) q11EdgeS004G035082Y = q11EdgeS004G035082P03 := by
  rw [q11EdgeS004G035082P03U_exact]
  exact q11EdgeS004G035082P03AtU_exact

end Li2Lean.P0.Q11Data
end
