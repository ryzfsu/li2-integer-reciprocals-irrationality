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
def q11EdgeS004G035082P01U : Rat := ((721842167676076727 : Rat) / 527093882947302500)
def q11EdgeS004G035082P01LogArgument : Rat := ((800609423263402362656630808791032529 : Rat) / 277827961440464629203992026506250000)
def q11EdgeS004G035082P01AtanArgument : Rat := ((103120309668010961 : Rat) / 75532572812500000)
theorem q11EdgeS004G035082P01U_exact : q11EdgeS004G035082X - pinnedEdge 1 = q11EdgeS004G035082P01U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (12 : Int) * 1054187765894605000) * (527093882947302500 : Int) = (721842167676076727 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 1) = N3.frac (721842167676076727) (527093882947302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P01U = N3.frac (721842167676076727) (527093882947302500) := rfl
  have hInt9 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (721842167676076727 : Int) * 527093882947302500 = (721842167676076727 : Int) * 527093882947302500 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 1) = q11EdgeS004G035082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P01LogArgument_exact : q11EdgeS004G035082P01U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P01LogArgument := by
  have hBridge1 : q11EdgeS004G035082P01U = N3.frac (721842167676076727) (527093882947302500) := rfl
  have hInt2 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (721842167676076727 : Int) * (721842167676076727 : Int) * (277827961440464629203992026506250000 : Int) = (521056115035297268808974558791032529 : Int) * 527093882947302500 * 527093882947302500 := rfl
  have hBridge6 : (q11EdgeS004G035082P01U * q11EdgeS004G035082P01U) = N3.frac (521056115035297268808974558791032529) (277827961440464629203992026506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01U ^ 2) = (q11EdgeS004G035082P01U * q11EdgeS004G035082P01U) := pow_two q11EdgeS004G035082P01U
  have hBridge8 : (q11EdgeS004G035082P01U ^ 2) = N3.frac (521056115035297268808974558791032529) (277827961440464629203992026506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((521056115035297268808974558791032529 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 277827961440464629203992026506250000) * (277827961440464629203992026506250000 : Int) = (800609423263402362656630808791032529 : Int) * 277827961440464629203992026506250000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P01U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (800609423263402362656630808791032529) (277827961440464629203992026506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P01LogArgument = N3.frac (800609423263402362656630808791032529) (277827961440464629203992026506250000) := rfl
  have hInt23 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (800609423263402362656630808791032529 : Int) * 277827961440464629203992026506250000 = (800609423263402362656630808791032529 : Int) * 277827961440464629203992026506250000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P01U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P01AtanArgument_exact : q11EdgeS004G035082P01U / q11EdgeS004G035082Y = q11EdgeS004G035082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P01U = N3.frac (721842167676076727) (527093882947302500) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75532572812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (721842167676076727 : Int) * 210837553178921 * (75532572812500000 : Int) = (103120309668010961 : Int) * 527093882947302500 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P01U / q11EdgeS004G035082Y) = N3.frac (103120309668010961) (75532572812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P01AtanArgument = N3.frac (103120309668010961) (75532572812500000) := rfl
  have hInt10 : (75532572812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75532572812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103120309668010961 : Int) * 75532572812500000 = (103120309668010961 : Int) * 75532572812500000 := rfl
  have hBridge13 : (q11EdgeS004G035082P01U / q11EdgeS004G035082Y) = q11EdgeS004G035082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P01LogK : Int := 2
def q11EdgeS004G035082P01LogDown : Rat := ((49506770621 : Rat) / 68719476736)
def q11EdgeS004G035082P01LogUp : Rat := ((792108329937 : Rat) / 1099511627776)
def q11EdgeS004G035082P01LogY : Rat := ((-19212706115 : Rat) / 118226247357)
theorem q11EdgeS004G035082P01LogK_exact : logRed q11EdgeS004G035082P01LogArgument = q11EdgeS004G035082P01LogK := by
  have hBridge1 : q11EdgeS004G035082P01LogArgument = N3.frac (800609423263402362656630808791032529) (277827961440464629203992026506250000) := rfl
  have hInt2 : (277827961440464629203992026506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-96106987715950119115055521356120431 : Int) * 800609423263402362656630808791032529 + (276948942100408343359596946562030906 : Int) * 277827961440464629203992026506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P01LogArgument.num = (800609423263402362656630808791032529 : Int) ∧ q11EdgeS004G035082P01LogArgument.den = (277827961440464629203992026506250000 : Nat) := N3.canonical hInt2 (-96106987715950119115055521356120431) (276948942100408343359596946562030906) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 800609423263402362656630808791032529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (800609423263402362656630808791032529 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 800609423263402362656630808791032529 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 117 ≤ 277827961440464629203992026506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (277827961440464629203992026506250000 : Nat) < 2 ^ (117 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 277827961440464629203992026506250000 = 117 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (800609423263402362656630808791032529 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (800609423263402362656630808791032529 : Int) * 277827961440464629203992026506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P01LogArgument / pow2z (2 : Int)) = N3.frac (800609423263402362656630808791032529) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (800609423263402362656630808791032529 : Int) * 3 ≤ (4 : Int) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043419113257226979293979997726902413 rfl
  have hBridge42 : (q11EdgeS004G035082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt45 : (2 : Int) * 1111311845761858516815968106025000000 ≤ (800609423263402362656630808791032529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179204578266490054337956214323097587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 117 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 800609423263402362656630808791032529 : Int) - (Nat.log2 277827961440464629203992026506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G035082P01LogDown_exact : rdn (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK) = q11EdgeS004G035082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogArgument = N3.frac (800609423263402362656630808791032529) (277827961440464629203992026506250000) := rfl
  have hInt10 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800609423263402362656630808791032529 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (800609423263402362656630808791032529 : Int) * 277827961440464629203992026506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK) = N3.frac (800609423263402362656630808791032529) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111311845761858516815968106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792108329936 : Int) * 1111311845761858516815968106025000000 ≤ (800609423263402362656630808791032529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628724450021947613195857128155925504 rfl
  have hInt18 : (800609423263402362656630808791032529 : Int) * 1099511627776 < ((792108329936 : Int)+1) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482587395739910903620110977869074495 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK)) = N3.frac (792108329936) 1099511627776 := root129_rdn_cert (792108329936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P01LogDown = N3.frac (49506770621) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792108329936 : Int) * 68719476736 = (49506770621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK)) = q11EdgeS004G035082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P01LogUp_exact : rup (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK) = q11EdgeS004G035082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogArgument = N3.frac (800609423263402362656630808791032529) (277827961440464629203992026506250000) := rfl
  have hInt10 : (277827961440464629203992026506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800609423263402362656630808791032529 : Int) * 1 * (1111311845761858516815968106025000000 : Int) = (800609423263402362656630808791032529 : Int) * 277827961440464629203992026506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK) = N3.frac (800609423263402362656630808791032529) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111311845761858516815968106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792108329937 : Int)-1) * 1111311845761858516815968106025000000 < (800609423263402362656630808791032529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628724450021947613195857128155925503 rfl
  have hInt18 : (800609423263402362656630808791032529 : Int) * 1099511627776 ≤ (792108329937 : Int) * 1111311845761858516815968106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482587395739910903620110977869074496 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK)) = N3.frac (792108329937) 1099511627776 := root129_rup_cert (792108329937 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P01LogUp = N3.frac (792108329937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792108329937 : Int) * 1099511627776 = (792108329937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P01LogArgument / pow2z q11EdgeS004G035082P01LogK)) = q11EdgeS004G035082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P01LogY_exact : logCoordinate q11EdgeS004G035082P01LogDown = q11EdgeS004G035082P01LogY := by
  have hBridge1 : q11EdgeS004G035082P01LogDown = N3.frac (49506770621) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((49506770621 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19212706115 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P01LogDown - (1 : Rat)) = N3.frac (-19212706115) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((49506770621 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (118226247357 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P01LogDown + (1 : Rat)) = N3.frac (118226247357) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19212706115 : Int) * 68719476736 * (118226247357 : Int) = (-19212706115 : Int) * 68719476736 * (118226247357 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P01LogDown - (1 : Rat)) / (q11EdgeS004G035082P01LogDown + (1 : Rat))) = N3.frac (-19212706115) (118226247357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P01LogDown = ((q11EdgeS004G035082P01LogDown - (1 : Rat)) / (q11EdgeS004G035082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P01LogDown = N3.frac (-19212706115) (118226247357) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt23 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19212706115 : Int) * 118226247357 = (-19212706115 : Int) * 118226247357 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P01LogDown = q11EdgeS004G035082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P01LogH0 : Rat := ((13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316 : Rat) / 13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391)
def q11EdgeS004G035082P01LogH1 : Rat := ((331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373 : Rat) / 979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159)
def q11EdgeS004G035082P01LogH2 : Rat := ((71439363397988366342630517334658660654549925742570453054005644400416 : Rat) / 350447449369514997526395908413757090239069380038684250335808886643955)
def q11EdgeS004G035082P01LogH3 : Rat := ((731384909951742014271134784236297741388287437 : Rat) / 5014470602112697778745545908875620381676777759)
def q11EdgeS004G035082P01LogH4 : Rat := ((5817557551542824810332 : Rat) / 51250633735101348113313)
def q11EdgeS004G035082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P01LogP1 : Rat := ((369128076261358393225 : Rat) / 13977445564118549485449)
def q11EdgeS004G035082P01LogP2 : Rat := ((136255536684411217743499579909153725900625 : Rat) / 195368984497897316055021269176972222662731601)
def q11EdgeS004G035082P01LogP3 : Rat := ((50295744136275660134322821213280830023447982718409416023265625 : Rat) / 2730759345736480500205682403224081222642099065236500651967341973849)
def q11EdgeS004G035082P01LogP4 : Rat := ((18565571277156931104525206525733138659990411512550421354602663992738772967375390625 : Rat) / 38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201)
def q11EdgeS004G035082P01LogP5 : Rat := ((6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625 : Rat) / 533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249)
def q11EdgeS004G035082P01LogP6 : Rat := ((2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625 : Rat) / 7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801)
theorem q11EdgeS004G035082P01LogH6_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 6 0 = q11EdgeS004G035082P01LogH6 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P01LogH5_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 5 1 = q11EdgeS004G035082P01LogH5 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (369128076261358393225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13977445564118549485449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH6)) = q11EdgeS004G035082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 5 0 q11EdgeS004G035082P01LogH6 q11EdgeS004G035082P01LogH5 q11EdgeS004G035082P01LogH6_exact hBridge32
theorem q11EdgeS004G035082P01LogH4_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 4 2 = q11EdgeS004G035082P01LogH4 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH4 = N3.frac (5817557551542824810332) (51250633735101348113313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153751901205304044339939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (369128076261358393225 : Int) * (1 : Int) * (153751901205304044339939 : Int) = (369128076261358393225 : Int) * 13977445564118549485449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH5) = N3.frac (369128076261358393225) (153751901205304044339939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153751901205304044339939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51250633735101348113313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153751901205304044339939 + (369128076261358393225 : Int) * 9) * (51250633735101348113313 : Int) = (5817557551542824810332 : Int) * 9 * 153751901205304044339939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH5)) = N3.frac (5817557551542824810332) (51250633735101348113313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51250633735101348113313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51250633735101348113313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5817557551542824810332 : Int) * 51250633735101348113313 = (5817557551542824810332 : Int) * 51250633735101348113313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH5)) = q11EdgeS004G035082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 4 1 q11EdgeS004G035082P01LogH5 q11EdgeS004G035082P01LogH4 q11EdgeS004G035082P01LogH5_exact hBridge32
theorem q11EdgeS004G035082P01LogH3_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 3 3 = q11EdgeS004G035082P01LogH3 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH3 = N3.frac (731384909951742014271134784236297741388287437) (5014470602112697778745545908875620381676777759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P01LogH4 = N3.frac (5817557551542824810332) (51250633735101348113313) := rfl
  have hInt19 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51250633735101348113313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716352943158956825535077986982231483096682537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (369128076261358393225 : Int) * (5817557551542824810332 : Int) * (716352943158956825535077986982231483096682537 : Int) = (2147423827540741248008113893438036898800700 : Int) * 13977445564118549485449 * 51250633735101348113313 := rfl
  have hBridge23 : ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH4) = N3.frac (2147423827540741248008113893438036898800700) (716352943158956825535077986982231483096682537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716352943158956825535077986982231483096682537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5014470602112697778745545908875620381676777759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716352943158956825535077986982231483096682537 + (2147423827540741248008113893438036898800700 : Int) * 7) * (5014470602112697778745545908875620381676777759 : Int) = (731384909951742014271134784236297741388287437 : Int) * 7 * 716352943158956825535077986982231483096682537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH4)) = N3.frac (731384909951742014271134784236297741388287437) (5014470602112697778745545908875620381676777759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5014470602112697778745545908875620381676777759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5014470602112697778745545908875620381676777759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (731384909951742014271134784236297741388287437 : Int) * 5014470602112697778745545908875620381676777759 = (731384909951742014271134784236297741388287437 : Int) * 5014470602112697778745545908875620381676777759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH4)) = q11EdgeS004G035082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 3 2 q11EdgeS004G035082P01LogH4 q11EdgeS004G035082P01LogH3 q11EdgeS004G035082P01LogH4_exact hBridge32
theorem q11EdgeS004G035082P01LogH2_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 2 4 = q11EdgeS004G035082P01LogH2 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH2 = N3.frac (71439363397988366342630517334658660654549925742570453054005644400416) (350447449369514997526395908413757090239069380038684250335808886643955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P01LogH3 = N3.frac (731384909951742014271134784236297741388287437) (5014470602112697778745545908875620381676777759) := rfl
  have hInt19 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5014470602112697778745545908875620381676777759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70089489873902999505279181682751418047813876007736850067161777328791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (369128076261358393225 : Int) * (731384909951742014271134784236297741388287437 : Int) * (70089489873902999505279181682751418047813876007736850067161777328791 : Int) = (269974704817073367470267130381448521347209946966720597368773414325 : Int) * 13977445564118549485449 * 5014470602112697778745545908875620381676777759 := rfl
  have hBridge23 : ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH3) = N3.frac (269974704817073367470267130381448521347209946966720597368773414325) (70089489873902999505279181682751418047813876007736850067161777328791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70089489873902999505279181682751418047813876007736850067161777328791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350447449369514997526395908413757090239069380038684250335808886643955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70089489873902999505279181682751418047813876007736850067161777328791 + (269974704817073367470267130381448521347209946966720597368773414325 : Int) * 5) * (350447449369514997526395908413757090239069380038684250335808886643955 : Int) = (71439363397988366342630517334658660654549925742570453054005644400416 : Int) * 5 * 70089489873902999505279181682751418047813876007736850067161777328791 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH3)) = N3.frac (71439363397988366342630517334658660654549925742570453054005644400416) (350447449369514997526395908413757090239069380038684250335808886643955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350447449369514997526395908413757090239069380038684250335808886643955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350447449369514997526395908413757090239069380038684250335808886643955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71439363397988366342630517334658660654549925742570453054005644400416 : Int) * 350447449369514997526395908413757090239069380038684250335808886643955 = (71439363397988366342630517334658660654549925742570453054005644400416 : Int) * 350447449369514997526395908413757090239069380038684250335808886643955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH3)) = q11EdgeS004G035082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 2 3 q11EdgeS004G035082P01LogH3 q11EdgeS004G035082P01LogH2 q11EdgeS004G035082P01LogH3_exact hBridge32
theorem q11EdgeS004G035082P01LogH1_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 1 5 = q11EdgeS004G035082P01LogH1 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH1 = N3.frac (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373) (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P01LogH2 = N3.frac (71439363397988366342630517334658660654549925742570453054005644400416) (350447449369514997526395908413757090239069380038684250335808886643955) := rfl
  have hInt19 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350447449369514997526395908413757090239069380038684250335808886643955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (369128076261358393225 : Int) * (71439363397988366342630517334658660654549925742570453054005644400416 : Int) * (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) = (5274054956087109033830695053435956270917562377560319601578941240444188210037888856316320 : Int) * 13977445564118549485449 * 350447449369514997526395908413757090239069380038684250335808886643955 := rfl
  have hBridge23 : ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH2) = N3.frac (5274054956087109033830695053435956270917562377560319601578941240444188210037888856316320) (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 + (5274054956087109033830695053435956270917562377560319601578941240444188210037888856316320 : Int) * 3) * (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) = (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373 : Int) * 3 * 979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH2)) = N3.frac (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373) (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373 : Int) * 979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 = (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373 : Int) * 979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH2)) = q11EdgeS004G035082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 1 4 q11EdgeS004G035082P01LogH2 q11EdgeS004G035082P01LogH1 q11EdgeS004G035082P01LogH2_exact hBridge32
theorem q11EdgeS004G035082P01LogH0_exact : hsum (q11EdgeS004G035082P01LogY ^ 2) 0 6 = q11EdgeS004G035082P01LogH0 := by
  have hBridge1 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt2 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge6 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge8 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P01LogH0 = N3.frac (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316) (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P01LogH1 = N3.frac (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373) (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159) := rfl
  have hInt19 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (369128076261358393225 : Int) * (331831398065859599954261624746040093622486751600937283511786600078152062285802051104070373 : Int) * (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) = (122488285611167796437344719315626870112631342504545606386642975832066551532501755667136517361061517944606422925 : Int) * 13977445564118549485449 * 979672029329317472761292789077812412054707567670130891730622976513123622227292486743262159 := rfl
  have hBridge23 : ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH1) = N3.frac (122488285611167796437344719315626870112631342504545606386642975832066551532501755667136517361061517944606422925) (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 + (122488285611167796437344719315626870112631342504545606386642975832066551532501755667136517361061517944606422925 : Int) * 1) * (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) = (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316 : Int) * 1 * 13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH1)) = N3.frac (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316) (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316 : Int) * 13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 = (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316 : Int) * 13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P01LogY ^ 2) * q11EdgeS004G035082P01LogH1)) = q11EdgeS004G035082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 0 5 q11EdgeS004G035082P01LogH1 q11EdgeS004G035082P01LogH0 q11EdgeS004G035082P01LogH1_exact hBridge32
theorem q11EdgeS004G035082P01LogP0_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P01LogP0 := by
  have hBridge1 : q11EdgeS004G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P01LogP1_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P01LogP1 := by
  have hBridge1 : q11EdgeS004G035082P01LogP1 = N3.frac (369128076261358393225) (13977445564118549485449) := rfl
  have hBridge2 : q11EdgeS004G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt4 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge8 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge10 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (369128076261358393225 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 1 * 13977445564118549485449 := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogP0 * (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369128076261358393225 : Int) * 13977445564118549485449 = (369128076261358393225 : Int) * 13977445564118549485449 := rfl
  have hBridge19 : (q11EdgeS004G035082P01LogP0 * (q11EdgeS004G035082P01LogY ^ 2)) = q11EdgeS004G035082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 0 q11EdgeS004G035082P01LogP0 q11EdgeS004G035082P01LogP1 q11EdgeS004G035082P01LogP0_exact hBridge19
theorem q11EdgeS004G035082P01LogP2_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P01LogP2 := by
  have hBridge1 : q11EdgeS004G035082P01LogP2 = N3.frac (136255536684411217743499579909153725900625) (195368984497897316055021269176972222662731601) := rfl
  have hBridge2 : q11EdgeS004G035082P01LogP1 = N3.frac (369128076261358393225) (13977445564118549485449) := rfl
  have hBridge3 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt4 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge8 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge10 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge9.trans hBridge8
  have hInt11 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195368984497897316055021269176972222662731601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (369128076261358393225 : Int) * (369128076261358393225 : Int) * (195368984497897316055021269176972222662731601 : Int) = (136255536684411217743499579909153725900625 : Int) * 13977445564118549485449 * 13977445564118549485449 := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogP1 * (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (136255536684411217743499579909153725900625) (195368984497897316055021269176972222662731601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195368984497897316055021269176972222662731601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195368984497897316055021269176972222662731601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136255536684411217743499579909153725900625 : Int) * 195368984497897316055021269176972222662731601 = (136255536684411217743499579909153725900625 : Int) * 195368984497897316055021269176972222662731601 := rfl
  have hBridge19 : (q11EdgeS004G035082P01LogP1 * (q11EdgeS004G035082P01LogY ^ 2)) = q11EdgeS004G035082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 1 q11EdgeS004G035082P01LogP1 q11EdgeS004G035082P01LogP2 q11EdgeS004G035082P01LogP1_exact hBridge19
theorem q11EdgeS004G035082P01LogP3_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P01LogP3 := by
  have hBridge1 : q11EdgeS004G035082P01LogP3 = N3.frac (50295744136275660134322821213280830023447982718409416023265625) (2730759345736480500205682403224081222642099065236500651967341973849) := rfl
  have hBridge2 : q11EdgeS004G035082P01LogP2 = N3.frac (136255536684411217743499579909153725900625) (195368984497897316055021269176972222662731601) := rfl
  have hBridge3 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt4 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge8 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge10 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge9.trans hBridge8
  have hInt11 : (195368984497897316055021269176972222662731601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2730759345736480500205682403224081222642099065236500651967341973849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136255536684411217743499579909153725900625 : Int) * (369128076261358393225 : Int) * (2730759345736480500205682403224081222642099065236500651967341973849 : Int) = (50295744136275660134322821213280830023447982718409416023265625 : Int) * 195368984497897316055021269176972222662731601 * 13977445564118549485449 := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogP2 * (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (50295744136275660134322821213280830023447982718409416023265625) (2730759345736480500205682403224081222642099065236500651967341973849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2730759345736480500205682403224081222642099065236500651967341973849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2730759345736480500205682403224081222642099065236500651967341973849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50295744136275660134322821213280830023447982718409416023265625 : Int) * 2730759345736480500205682403224081222642099065236500651967341973849 = (50295744136275660134322821213280830023447982718409416023265625 : Int) * 2730759345736480500205682403224081222642099065236500651967341973849 := rfl
  have hBridge19 : (q11EdgeS004G035082P01LogP2 * (q11EdgeS004G035082P01LogY ^ 2)) = q11EdgeS004G035082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 2 q11EdgeS004G035082P01LogP2 q11EdgeS004G035082P01LogP3 q11EdgeS004G035082P01LogP2_exact hBridge19
theorem q11EdgeS004G035082P01LogP4_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P01LogP4 := by
  have hBridge1 : q11EdgeS004G035082P01LogP4 = N3.frac (18565571277156931104525206525733138659990411512550421354602663992738772967375390625) (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201) := rfl
  have hBridge2 : q11EdgeS004G035082P01LogP3 = N3.frac (50295744136275660134322821213280830023447982718409416023265625) (2730759345736480500205682403224081222642099065236500651967341973849) := rfl
  have hBridge3 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt4 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge8 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge10 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge9.trans hBridge8
  have hInt11 : (2730759345736480500205682403224081222642099065236500651967341973849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50295744136275660134322821213280830023447982718409416023265625 : Int) * (369128076261358393225 : Int) * (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 : Int) = (18565571277156931104525206525733138659990411512550421354602663992738772967375390625 : Int) * 2730759345736480500205682403224081222642099065236500651967341973849 * 13977445564118549485449 := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogP3 * (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (18565571277156931104525206525733138659990411512550421354602663992738772967375390625) (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18565571277156931104525206525733138659990411512550421354602663992738772967375390625 : Int) * 38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 = (18565571277156931104525206525733138659990411512550421354602663992738772967375390625 : Int) * 38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 := rfl
  have hBridge19 : (q11EdgeS004G035082P01LogP3 * (q11EdgeS004G035082P01LogY ^ 2)) = q11EdgeS004G035082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 3 q11EdgeS004G035082P01LogP3 q11EdgeS004G035082P01LogP4 q11EdgeS004G035082P01LogP3_exact hBridge19
theorem q11EdgeS004G035082P01LogP5_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P01LogP5 := by
  have hBridge1 : q11EdgeS004G035082P01LogP5 = N3.frac (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625) (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249) := rfl
  have hBridge2 : q11EdgeS004G035082P01LogP4 = N3.frac (18565571277156931104525206525733138659990411512550421354602663992738772967375390625) (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201) := rfl
  have hBridge3 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt4 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge8 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge10 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge9.trans hBridge8
  have hInt11 : (38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18565571277156931104525206525733138659990411512550421354602663992738772967375390625 : Int) * (369128076261358393225 : Int) * (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 : Int) = (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625 : Int) * 38169040103739641795894524249784899170962632506628476301193102981030790476388018964023201 * 13977445564118549485449 := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogP4 * (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625) (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625 : Int) * 533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 = (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625 : Int) * 533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 := rfl
  have hBridge19 : (q11EdgeS004G035082P01LogP4 * (q11EdgeS004G035082P01LogY ^ 2)) = q11EdgeS004G035082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 4 q11EdgeS004G035082P01LogP4 q11EdgeS004G035082P01LogP5 q11EdgeS004G035082P01LogP4_exact hBridge19
theorem q11EdgeS004G035082P01LogP6_exact : (q11EdgeS004G035082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P01LogP6 := by
  have hBridge1 : q11EdgeS004G035082P01LogP6 = N3.frac (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625) (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801) := rfl
  have hBridge2 : q11EdgeS004G035082P01LogP5 = N3.frac (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625) (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249) := rfl
  have hBridge3 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hInt4 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge8 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge10 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge9.trans hBridge8
  have hInt11 : (533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6853073610230068606979891037997250467080376515387210434440515151149821455494857481065984939156728515625 : Int) * (369128076261358393225 : Int) * (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 : Int) = (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625 : Int) * 533505680284678676095355491502613237001847577885184363437857952116921331594792030630035495642783768521447902249 * 13977445564118549485449 := rfl
  have hBridge15 : (q11EdgeS004G035082P01LogP5 * (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625) (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625 : Int) * 7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 = (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625 : Int) * 7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 := rfl
  have hBridge19 : (q11EdgeS004G035082P01LogP5 * (q11EdgeS004G035082P01LogY ^ 2)) = q11EdgeS004G035082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01LogY ^ 2) 5 q11EdgeS004G035082P01LogP5 q11EdgeS004G035082P01LogP6 q11EdgeS004G035082P01LogP5_exact hBridge19
def q11EdgeS004G035082P01LogPositive : QI := ⟨((1163691373005 : Rat) / 1099511627776), ((145461421657 : Rat) / 137438953472)⟩
theorem q11EdgeS004G035082P01LogPositive_exact : logPos q11EdgeS004G035082P01LogArgument q11EdgeS004G035082P01LogK = q11EdgeS004G035082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P01LogArgument q11EdgeS004G035082P01LogK q11EdgeS004G035082P01LogDown q11EdgeS004G035082P01LogUp q11EdgeS004G035082P01LogY q11EdgeS004G035082P01LogH0 q11EdgeS004G035082P01LogP6 q11EdgeS004G035082P01LogPositive
    q11EdgeS004G035082P01LogDown_exact q11EdgeS004G035082P01LogUp_exact q11EdgeS004G035082P01LogY_exact q11EdgeS004G035082P01LogH0_exact q11EdgeS004G035082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P01LogDown = N3.frac (49506770621) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G035082P01LogUp = N3.frac (792108329937) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P01LogY = N3.frac (-19212706115) (118226247357) := rfl
  have hBridge7 : q11EdgeS004G035082P01LogH0 = N3.frac (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316) (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391) := rfl
  have hBridge8 : q11EdgeS004G035082P01LogP6 = N3.frac (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625) (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (49506770621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49506770620 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (118226247357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118226247356 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19212706115 : Int) * 1 < (0 : Int) * 118226247357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19212706114 rfl
  have hBridge16 : q11EdgeS004G035082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082P01LogY) = N3.frac (19212706115) (118226247357) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19212706115) (118226247357))
  have hInt18 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19212706115 : Int) * (13815800746251253816218135667882699953160052508224277601291663746833047395798830541838047572192511576661769247316 : Int) * (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) = (-265438919481123027521271261320229558492788354398481666061793879967303101585349016861020619929923971126137865304627060537340 : Int) * 118226247357 * 13693312460640086019780790948567073083047421165719731994905020771000980844266328786170911054831450058717162824391 := rfl
  have hBridge22 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0) = N3.frac (-265438919481123027521271261320229558492788354398481666061793879967303101585349016861020619929923971126137865304627060537340) (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-265438919481123027521271261320229558492788354398481666061793879967303101585349016861020619929923971126137865304627060537340 : Int) * (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) = (-530877838962246055042542522640459116985576708796963332123587759934606203170698033722041239859847942252275730609254121074680 : Int) * 1 * 1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) = N3.frac (-530877838962246055042542522640459116985576708796963332123587759934606203170698033722041239859847942252275730609254121074680) (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (881618636395856301145580459620035174742882799715676091922069615661742644166191911907998820691228258739693298977086849468367207984414337857150957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19212706115 : Int) * (2529661878221707449664868003247346299780019524524473345661777302053110023356121716733860248137676943327044138791289306640625 : Int) * (881618636395856301145580459620035174742882799715676091922069615661742644166191911907998820691228258739693298977086849468367207984414337857150957 : Int) = (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * 118226247357 * 7457046604327131042236286816595648013915526378400839999877266980364845144546812818178916265534125869224372517415577445768079399874801 := rfl
  have hBridge32 : ((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) = N3.frac (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875) (881618636395856301145580459620035174742882799715676091922069615661742644166191911907998820691228258739693298977086849468367207984414337857150957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (118226247357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19212706115 : Int) * (-19212706115 : Int) * (13977445564118549485449 : Int) = (369128076261358393225 : Int) * 118226247357 * 118226247357 := rfl
  have hBridge37 : (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) = N3.frac (369128076261358393225) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082P01LogY ^ 2) = (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogY) := pow_two q11EdgeS004G035082P01LogY
  have hBridge39 : (q11EdgeS004G035082P01LogY ^ 2) = N3.frac (369128076261358393225) (13977445564118549485449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13977445564118549485449 - (369128076261358393225 : Int) * 1) * (13977445564118549485449 : Int) = (13608317487857191092224 : Int) * 1 * 13977445564118549485449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2)) = N3.frac (13608317487857191092224) (13977445564118549485449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (881618636395856301145580459620035174742882799715676091922069615661742644166191911907998820691228258739693298977086849468367207984414337857150957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13977445564118549485449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (858336113866534125064296075024383697673852849078849380644240194604559517613738341428549410505245164953552287991650289417999566660899545160876032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13608317487857191092224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * 13977445564118549485449 * (858336113866534125064296075024383697673852849078849380644240194604559517613738341428549410505245164953552287991650289417999566660899545160876032 : Int) = (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * 881618636395856301145580459620035174742882799715676091922069615661742644166191911907998820691228258739693298977086849468367207984414337857150957 * (13608317487857191092224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))) = N3.frac (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875) (858336113866534125064296075024383697673852849078849380644240194604559517613738341428549410505245164953552287991650289417999566660899545160876032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (858336113866534125064296075024383697673852849078849380644240194604559517613738341428549410505245164953552287991650289417999566660899545160876032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) = (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * 1 * 858336113866534125064296075024383697673852849078849380644240194604559517613738341428549410505245164953552287991650289417999566660899545160876032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2)))) = N3.frac (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875) (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G035082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G035082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792108329937 : Int) * 68719476736 - (49506770621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G035082P01LogUp - q11EdgeS004G035082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792108329936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49506770621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (792108329936 : Int) = (1 : Int) * 1099511627776 * (49506770621 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082P01LogUp - q11EdgeS004G035082P01LogDown) / q11EdgeS004G035082P01LogDown) = N3.frac (1) (792108329936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-530877838962246055042542522640459116985576708796963332123587759934606203170698033722041239859847942252275730609254121074680 : Int) * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 - (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * 1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587) * (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) = (-140734172383649053059639864922061526455844006449812202997743189822131502980424264904541935669230491035083491989734550901099219379554512652804115 : Int) * 1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) = N3.frac (-140734172383649053059639864922061526455844006449812202997743189822131502980424264904541935669230491035083491989734550901099219379554512652804115) (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (204643276659616023317407625919433521669829571027481408272800491953983191874918542248856880785285273779285499570763180117130176224923025408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-140734172383649053059639864922061526455844006449812202997743189822131502980424264904541935669230491035083491989734550901099219379554512652804115 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016) * (204643276659616023317407625919433521669829571027481408272800491953983191874918542248856880785285273779285499570763180117130176224923025408000000000000000000000 : Int) = (216588537652835489733326946767175247942727485197960834297438528149532331639488777524829500577177076208085327914040446800205200344700523158001454468274619474897 : Int) * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogK : Rat) * L2.lo)) = N3.frac (216588537652835489733326946767175247942727485197960834297438528149532331639488777524829500577177076208085327914040446800205200344700523158001454468274619474897) (204643276659616023317407625919433521669829571027481408272800491953983191874918542248856880785285273779285499570763180117130176224923025408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-530877838962246055042542522640459116985576708796963332123587759934606203170698033722041239859847942252275730609254121074680 : Int) * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 + (48601650236592584043917264186658130111306204273650741515350537492923989000501952529776934616950163170954009370230312770428446044921875 : Int) * 1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587) * (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) = (-140734172286445752586454696834226998082527746227199794450441706791430427994576286903538030609676621801183165647826532160638593838697620562960365 : Int) * 1618908946108325136324361385602397447021861018099338323765388049393584813783849682260131691246548804584887466177695118884587 * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) = N3.frac (-140734172286445752586454696834226998082527746227199794450441706791430427994576286903538030609676621801183165647826532160638593838697620562960365) (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792108329936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (61309722419038151790306862501741692690989489219917812903160013900325679829552738673467815036088940353825163427975020672714254761492824654348288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-140734172286445752586454696834226998082527746227199794450441706791430427994576286903538030609676621801183165647826532160638593838697620562960365 : Int) * 792108329936 + (1 : Int) * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016) * (61309722419038151790306862501741692690989489219917812903160013900325679829552738673467815036088940353825163427975020672714254761492824654348288 : Int) = (-20104881755129135404980684895421876826640354741613112168210107402340022538198526929736558535353202851242599583212027935493006837881461937601387 : Int) * 429168056933267062532148037512191848836926424539424690322120097302279758806869170714274705252622582476776143995825144708999783330449772580438016 * 792108329936 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogUp - q11EdgeS004G035082P01LogDown) / q11EdgeS004G035082P01LogDown)) = N3.frac (-20104881755129135404980684895421876826640354741613112168210107402340022538198526929736558535353202851242599583212027935493006837881461937601387) (61309722419038151790306862501741692690989489219917812903160013900325679829552738673467815036088940353825163427975020672714254761492824654348288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61309722419038151790306862501741692690989489219917812903160013900325679829552738673467815036088940353825163427975020672714254761492824654348288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29234753808516574759629660845633360238547081575354486896114355993426170267845506035550982969326467682755071367251882873875739460703289344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20104881755129135404980684895421876826640354741613112168210107402340022538198526929736558535353202851242599583212027935493006837881461937601387 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 61309722419038151790306862501741692690989489219917812903160013900325679829552738673467815036088940353825163427975020672714254761492824654348288) * (29234753808516574759629660845633360238547081575354486896114355993426170267845506035550982969326467682755071367251882873875739460703289344000000000000000000000 : Int) = (30941219671349141133911914814175880184719402474772505153008058755103398933144704638531672766126896254795102114223844773806548807666323588293720777219496749209 : Int) * 61309722419038151790306862501741692690989489219917812903160013900325679829552738673467815036088940353825163427975020672714254761492824654348288 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogUp - q11EdgeS004G035082P01LogDown) / q11EdgeS004G035082P01LogDown)) + ((q11EdgeS004G035082P01LogK : Rat) * L2.hi)) = N3.frac (30941219671349141133911914814175880184719402474772505153008058755103398933144704638531672766126896254795102114223844773806548807666323588293720777219496749209) (29234753808516574759629660845633360238547081575354486896114355993426170267845506035550982969326467682755071367251882873875739460703289344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (204643276659616023317407625919433521669829571027481408272800491953983191874918542248856880785285273779285499570763180117130176224923025408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1163691373005 : Int) * 204643276659616023317407625919433521669829571027481408272800491953983191874918542248856880785285273779285499570763180117130176224923025408000000000000000000000 ≤ (216588537652835489733326946767175247942727485197960834297438528149532331639488777524829500577177076208085327914040446800205200344700523158001454468274619474897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21975488300272272537937407178298677864853934185475354619735262458653924704244443706875731720232263680599040192618990323585375218942930348175409030990839939072 rfl
  have hInt115 : (216588537652835489733326946767175247942727485197960834297438528149532331639488777524829500577177076208085327914040446800205200344700523158001454468274619474897 : Int) * 1099511627776 < ((1163691373005 : Int)+1) * 204643276659616023317407625919433521669829571027481408272800491953983191874918542248856880785285273779285499570763180117130176224923025408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182667788359343750779470218741134843804975636842006053653065229495329267170674098541981149065053010098686459378144189793544801005980095059824590969009160060927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogK : Rat) * L2.lo))) = N3.frac (1163691373005) 1099511627776 := root129_rdn_cert (1163691373005 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29234753808516574759629660845633360238547081575354486896114355993426170267845506035550982969326467682755071367251882873875739460703289344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1163691373256 : Int)-1) * 29234753808516574759629660845633360238547081575354486896114355993426170267845506035550982969326467682755071367251882873875739460703289344000000000000000000000 < (30941219671349141133911914814175880184719402474772505153008058755103398933144704638531672766126896254795102114223844773806548807666323588293720777219496749209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15391721704736287250581035623406032450428296508021175159546476727647906975982991475717535920814089789524633096313789991587511607406095440240729966328030429183 rfl
  have hInt119 : (30941219671349141133911914814175880184719402474772505153008058755103398933144704638531672766126896254795102114223844773806548807666323588293720777219496749209 : Int) * 1099511627776 ≤ (1163691373256 : Int) * 29234753808516574759629660845633360238547081575354486896114355993426170267845506035550982969326467682755071367251882873875739460703289344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13843032103780287509048625222227327788118785067333311736567879265778263291862514559833447048512377893230438270938092882288227853297193903759270033671969570816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogUp - q11EdgeS004G035082P01LogDown) / q11EdgeS004G035082P01LogDown)) + ((q11EdgeS004G035082P01LogK : Rat) * L2.hi))) = N3.frac (1163691373256) 1099511627776 := root129_rup_cert (1163691373256 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082P01LogPositive.lo = N3.frac (1163691373005) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G035082P01LogPositive.hi = N3.frac (145461421657) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1163691373005 : Int) * 1099511627776 = (1163691373005 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogK : Rat) * L2.lo))) = q11EdgeS004G035082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1163691373256 : Int) * 137438953472 = (145461421657 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082P01LogY * q11EdgeS004G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082P01LogY) * q11EdgeS004G035082P01LogP6) / ((1 : Rat) - (q11EdgeS004G035082P01LogY ^ 2))))) + ((q11EdgeS004G035082P01LogUp - q11EdgeS004G035082P01LogDown) / q11EdgeS004G035082P01LogDown)) + ((q11EdgeS004G035082P01LogK : Rat) * L2.hi))) = q11EdgeS004G035082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082P01LogValue : QI := ⟨((1163691373005 : Rat) / 1099511627776), ((145461421657 : Rat) / 137438953472)⟩
theorem q11EdgeS004G035082P01LogValue_exact : logI q11EdgeS004G035082P01LogArgument = q11EdgeS004G035082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P01LogArgument q11EdgeS004G035082P01LogK q11EdgeS004G035082P01LogPositive q11EdgeS004G035082P01LogValue q11EdgeS004G035082P01LogK_exact q11EdgeS004G035082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P01LogArgument = N3.frac (800609423263402362656630808791032529) (277827961440464629203992026506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (277827961440464629203992026506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277827961440464629203992026506249999 rfl
  have hInt7 : (0 : Int) * 277827961440464629203992026506250000 < (800609423263402362656630808791032529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800609423263402362656630808791032528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P01LogPositive.lo = N3.frac (1163691373005) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082P01LogPositive.hi = N3.frac (145461421657) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G035082P01LogValue.lo = N3.frac (1163691373005) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082P01LogValue.hi = N3.frac (145461421657) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1163691373005 : Int) * 1099511627776 = (1163691373005 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082P01LogPositive.lo = q11EdgeS004G035082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (145461421657 : Int) * 137438953472 = (145461421657 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G035082P01LogPositive.hi = q11EdgeS004G035082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P01AtanMagnitude : Rat := ((103120309668010961 : Rat) / 75532572812500000)
def q11EdgeS004G035082P01AtanReduced : Rat := ((75532572812500000 : Rat) / 103120309668010961)
def q11EdgeS004G035082P01AtanRatio : Rat := ((-7230637754032883 : Rat) / 639078957109543844)
def q11EdgeS004G035082P01AtanDown : Rat := ((-3110010977 : Rat) / 274877906944)
def q11EdgeS004G035082P01AtanUp : Rat := ((-12440043907 : Rat) / 1099511627776)
def q11EdgeS004G035082P01AtanIndex : Nat := 3
theorem q11EdgeS004G035082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P01AtanArgument = q11EdgeS004G035082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P01AtanArgument = N3.frac (103120309668010961) (75532572812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75532572812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75532572812499999 rfl
  have hInt5 : (0 : Int) * 75532572812500000 ≤ (103120309668010961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103120309668010961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P01AtanMagnitude = N3.frac (103120309668010961) (75532572812500000) := rfl
  have hInt8 : (75532572812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75532572812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (103120309668010961 : Int) * 75532572812500000 = (103120309668010961 : Int) * 75532572812500000 := rfl
  have hBridge11 : q11EdgeS004G035082P01AtanArgument = q11EdgeS004G035082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P01AtanMagnitude = q11EdgeS004G035082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P01AtanMagnitude = N3.frac (103120309668010961) (75532572812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75532572812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75532572812499999 rfl
  have hInt5 : (1 : Int) * 75532572812500000 < (103120309668010961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27587736855510960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75532572812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75532572812500000 * (103120309668010961 : Int) = (75532572812500000 : Int) * 1 * (103120309668010961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082P01AtanMagnitude) = N3.frac (75532572812500000) (103120309668010961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082P01AtanReduced = N3.frac (75532572812500000) (103120309668010961) := rfl
  have hInt14 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75532572812500000 : Int) * 103120309668010961 = (75532572812500000 : Int) * 103120309668010961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082P01AtanMagnitude) = q11EdgeS004G035082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082P01AtanIndex_exact : atIdx q11EdgeS004G035082P01AtanReduced = q11EdgeS004G035082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P01AtanReduced = N3.frac (75532572812500000) (103120309668010961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (103120309668010961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103120309668010960 rfl
  have hInt12 : (1 : Int) * 103120309668010961 ≤ (75532572812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501140272831989039 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (103120309668010961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103120309668010960 rfl
  have hInt24 : (3 : Int) * 103120309668010961 ≤ (75532572812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294899653495967117 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (103120309668010961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103120309668010960 rfl
  have hInt36 : (5 : Int) * 103120309668010961 ≤ (75532572812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88659034159945195 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P01AtanIndex]
theorem q11EdgeS004G035082P01AtanRatio_exact : (q11EdgeS004G035082P01AtanReduced - (q11EdgeS004G035082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P01AtanReduced * ((q11EdgeS004G035082P01AtanIndex : Rat) / 4)) = q11EdgeS004G035082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P01AtanReduced = N3.frac (75532572812500000) (103120309668010961) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (412481238672043844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75532572812500000 : Int) * 4 - (3 : Int) * 103120309668010961) * (412481238672043844 : Int) = (-7230637754032883 : Int) * 103120309668010961 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P01AtanReduced - ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7230637754032883) (412481238672043844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75532572812500000 : Int) * (3 : Int) * (103120309668010961 : Int) = (56649429609375000 : Int) * 103120309668010961 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P01AtanReduced * ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (56649429609375000) (103120309668010961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 103120309668010961 + (56649429609375000 : Int) * 1) * (103120309668010961 : Int) = (159769739277385961 : Int) * 1 * 103120309668010961 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P01AtanReduced * ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (159769739277385961) (103120309668010961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (412481238672043844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (103120309668010961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (639078957109543844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159769739277385961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7230637754032883 : Int) * 103120309668010961 * (639078957109543844 : Int) = (-7230637754032883 : Int) * 412481238672043844 * (159769739277385961 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P01AtanReduced - ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P01AtanReduced * ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7230637754032883) (639078957109543844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P01AtanRatio = N3.frac (-7230637754032883) (639078957109543844) := rfl
  have hInt35 : (639078957109543844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (639078957109543844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7230637754032883 : Int) * 639078957109543844 = (-7230637754032883 : Int) * 639078957109543844 := rfl
  have hBridge38 : ((q11EdgeS004G035082P01AtanReduced - ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P01AtanReduced * ((q11EdgeS004G035082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P01AtanDown_exact : rdn q11EdgeS004G035082P01AtanRatio = q11EdgeS004G035082P01AtanDown := by
  have hBridge1 : q11EdgeS004G035082P01AtanRatio = N3.frac (-7230637754032883) (639078957109543844) := rfl
  have hInt2 : 0 < (639078957109543844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12440043908 : Int) * 639078957109543844 ≤ (-7230637754032883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326278289250944144 rfl
  have hInt4 : (-7230637754032883 : Int) * 1099511627776 < ((-12440043908 : Int)+1) * 639078957109543844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312800667858599699 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P01AtanRatio) = N3.frac (-12440043908) 1099511627776 := root129_rdn_cert (-12440043908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12440043908 : Int) * 274877906944 = (-3110010977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P01AtanRatio) = q11EdgeS004G035082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P01AtanUp_exact : rup q11EdgeS004G035082P01AtanRatio = q11EdgeS004G035082P01AtanUp := by
  have hBridge1 : q11EdgeS004G035082P01AtanRatio = N3.frac (-7230637754032883) (639078957109543844) := rfl
  have hInt2 : 0 < (639078957109543844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12440043907 : Int)-1) * 639078957109543844 < (-7230637754032883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326278289250944143 rfl
  have hInt4 : (-7230637754032883 : Int) * 1099511627776 ≤ (-12440043907 : Int) * 639078957109543844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312800667858599700 rfl
  have hBridge5 : (rup q11EdgeS004G035082P01AtanRatio) = N3.frac (-12440043907) 1099511627776 := root129_rup_cert (-12440043907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P01AtanUp = N3.frac (-12440043907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12440043907 : Int) * 1099511627776 = (-12440043907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P01AtanRatio) = q11EdgeS004G035082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P01AtanH0 : Rat := ((8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G035082P01AtanH1 : Rat := ((37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G035082P01AtanH2 : Rat := ((298904558298337710744130321741578032465547183841814138097933849779291653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G035082P01AtanH3 : Rat := ((565133819960571838099733577165303604706773534399 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G035082P01AtanH4 : Rat := ((831049451470564013159735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G035082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P01AtanP1 : Rat := ((9672168277060494529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G035082P01AtanP2 : Rat := ((93550839179775375257655372654038931841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G035082P01AtanP3 : Rat := ((904839459007011398506600254435018767888510973086384397889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G035082P01AtanP4 : Rat := ((8751759511240195406106188118316805170454208728122103749717924067716243649281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G035082P01AtanP5 : Rat := ((84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G035082P01AtanP6 : Rat := ((818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G035082P01AtanH6_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 6 0 = q11EdgeS004G035082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P01AtanH5_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 5 1 = q11EdgeS004G035082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9672168277060494529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH6)) = q11EdgeS004G035082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P01AtanDown ^ 2) 5 0 q11EdgeS004G035082P01AtanH6 q11EdgeS004G035082P01AtanH5 q11EdgeS004G035082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a136ce7ecef24d6 : q11EdgeS004G035082P01AtanH4 = N3.frac (831049451470564013159735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanH4_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 4 2 = q11EdgeS004G035082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH4 = N3.frac (831049451470564013159735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a136ce7ecef24d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9672168277060494529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-9672168277060494529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH5) = N3.frac (-9672168277060494529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-9672168277060494529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831049451470564013159735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH5)) = N3.frac (831049451470564013159735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831049451470564013159735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831049451470564013159735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH5)) = q11EdgeS004G035082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P01AtanDown ^ 2) 4 1 q11EdgeS004G035082P01AtanH5 q11EdgeS004G035082P01AtanH4 q11EdgeS004G035082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e212ebb587e39755 : q11EdgeS004G035082P01AtanH3 = N3.frac (565133819960571838099733577165303604706773534399) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanH3_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 3 3 = q11EdgeS004G035082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH3 = N3.frac (565133819960571838099733577165303604706773534399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e212ebb587e39755
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P01AtanH4 = N3.frac (831049451470564013159735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a136ce7ecef24d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9672168277060494529 : Int) * (831049451470564013159735 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-8038050141182114192523819528067042970589815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH4) = N3.frac (-8038050141182114192523819528067042970589815) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-8038050141182114192523819528067042970589815 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565133819960571838099733577165303604706773534399 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH4)) = N3.frac (565133819960571838099733577165303604706773534399) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565133819960571838099733577165303604706773534399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565133819960571838099733577165303604706773534399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH4)) = q11EdgeS004G035082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P01AtanDown ^ 2) 3 2 q11EdgeS004G035082P01AtanH4 q11EdgeS004G035082P01AtanH3 q11EdgeS004G035082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f45ece4b3570e57b : q11EdgeS004G035082P01AtanH2 = N3.frac (298904558298337710744130321741578032465547183841814138097933849779291653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanH2_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 2 4 = q11EdgeS004G035082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH2 = N3.frac (298904558298337710744130321741578032465547183841814138097933849779291653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f45ece4b3570e57b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P01AtanH3 = N3.frac (565133819960571838099733577165303604706773534399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e212ebb587e39755
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9672168277060494529 : Int) * (565133819960571838099733577165303604706773534399 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-5466069405716659827508308659126488748294703063145914508596132803071 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH3) = N3.frac (-5466069405716659827508308659126488748294703063145914508596132803071) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-5466069405716659827508308659126488748294703063145914508596132803071 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298904558298337710744130321741578032465547183841814138097933849779291653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH3)) = N3.frac (298904558298337710744130321741578032465547183841814138097933849779291653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298904558298337710744130321741578032465547183841814138097933849779291653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298904558298337710744130321741578032465547183841814138097933849779291653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH3)) = q11EdgeS004G035082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P01AtanDown ^ 2) 2 3 q11EdgeS004G035082P01AtanH3 q11EdgeS004G035082P01AtanH2 q11EdgeS004G035082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e79b84b96daf846 : q11EdgeS004G035082P01AtanH1 = N3.frac (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanH1_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 1 5 = q11EdgeS004G035082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH1 = N3.frac (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6e79b84b96daf846
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P01AtanH2 = N3.frac (298904558298337710744130321741578032465547183841814138097933849779291653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f45ece4b3570e57b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9672168277060494529 : Int) * (298904558298337710744130321741578032465547183841814138097933849779291653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-2891055186641961198162390343197098840861716789792231678254719857869523641793046883501866437 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH2) = N3.frac (-2891055186641961198162390343197098840861716789792231678254719857869523641793046883501866437) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-2891055186641961198162390343197098840861716789792231678254719857869523641793046883501866437 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH2)) = N3.frac (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH2)) = q11EdgeS004G035082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P01AtanDown ^ 2) 1 4 q11EdgeS004G035082P01AtanH2 q11EdgeS004G035082P01AtanH1 q11EdgeS004G035082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12dedfe7c680d3fc : q11EdgeS004G035082P01AtanH0 = N3.frac (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanH0_exact : hsum (-q11EdgeS004G035082P01AtanDown ^ 2) 0 6 = q11EdgeS004G035082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge8 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (-9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P01AtanH0 = N3.frac (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12dedfe7c680d3fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P01AtanH1 = N3.frac (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6e79b84b96daf846
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9672168277060494529 : Int) * (37641533787474660913042713931462111317390274198156709680077620784211096895984669283385681642043 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-364075248999113182081774458945243014247670427233234033389143925466968470221497547864395267693708758406190337882747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH1) = N3.frac (-364075248999113182081774458945243014247670427233234033389143925466968470221497547864395267693708758406190337882747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-364075248999113182081774458945243014247670427233234033389143925466968470221497547864395267693708758406190337882747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH1)) = N3.frac (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P01AtanDown ^ 2)) * q11EdgeS004G035082P01AtanH1)) = q11EdgeS004G035082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P01AtanDown ^ 2) 0 5 q11EdgeS004G035082P01AtanH1 q11EdgeS004G035082P01AtanH0 q11EdgeS004G035082P01AtanH1_exact hBridge33
theorem q11EdgeS004G035082P01AtanP0_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb3d6c8096213a36 : q11EdgeS004G035082P01AtanP1 = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanP1_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP1 = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb3d6c8096213a36
  have hBridge2 : q11EdgeS004G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge10 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9672168277060494529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01AtanP0 * (q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9672168277060494529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (9672168277060494529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P01AtanP0 * (q11EdgeS004G035082P01AtanDown ^ 2)) = q11EdgeS004G035082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01AtanDown ^ 2) 0 q11EdgeS004G035082P01AtanP0 q11EdgeS004G035082P01AtanP1 q11EdgeS004G035082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43461132eec72f4a : q11EdgeS004G035082P01AtanP2 = N3.frac (93550839179775375257655372654038931841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanP2_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP2 = N3.frac (93550839179775375257655372654038931841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_43461132eec72f4a
  have hBridge2 : q11EdgeS004G035082P01AtanP1 = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb3d6c8096213a36
  have hBridge3 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge10 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9672168277060494529 : Int) * (9672168277060494529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (93550839179775375257655372654038931841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01AtanP1 * (q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (93550839179775375257655372654038931841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93550839179775375257655372654038931841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (93550839179775375257655372654038931841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P01AtanP1 * (q11EdgeS004G035082P01AtanDown ^ 2)) = q11EdgeS004G035082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01AtanDown ^ 2) 1 q11EdgeS004G035082P01AtanP1 q11EdgeS004G035082P01AtanP2 q11EdgeS004G035082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c83e42842278a697 : q11EdgeS004G035082P01AtanP3 = N3.frac (904839459007011398506600254435018767888510973086384397889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanP3_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP3 = N3.frac (904839459007011398506600254435018767888510973086384397889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c83e42842278a697
  have hBridge2 : q11EdgeS004G035082P01AtanP2 = N3.frac (93550839179775375257655372654038931841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_43461132eec72f4a
  have hBridge3 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge10 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93550839179775375257655372654038931841 : Int) * (9672168277060494529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (904839459007011398506600254435018767888510973086384397889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01AtanP2 * (q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (904839459007011398506600254435018767888510973086384397889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (904839459007011398506600254435018767888510973086384397889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (904839459007011398506600254435018767888510973086384397889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P01AtanP2 * (q11EdgeS004G035082P01AtanDown ^ 2)) = q11EdgeS004G035082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01AtanDown ^ 2) 2 q11EdgeS004G035082P01AtanP2 q11EdgeS004G035082P01AtanP3 q11EdgeS004G035082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c95d91f58e82298 : q11EdgeS004G035082P01AtanP4 = N3.frac (8751759511240195406106188118316805170454208728122103749717924067716243649281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanP4_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP4 = N3.frac (8751759511240195406106188118316805170454208728122103749717924067716243649281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1c95d91f58e82298
  have hBridge2 : q11EdgeS004G035082P01AtanP3 = N3.frac (904839459007011398506600254435018767888510973086384397889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c83e42842278a697
  have hBridge3 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge10 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (904839459007011398506600254435018767888510973086384397889 : Int) * (9672168277060494529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8751759511240195406106188118316805170454208728122103749717924067716243649281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01AtanP3 * (q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (8751759511240195406106188118316805170454208728122103749717924067716243649281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8751759511240195406106188118316805170454208728122103749717924067716243649281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8751759511240195406106188118316805170454208728122103749717924067716243649281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P01AtanP3 * (q11EdgeS004G035082P01AtanDown ^ 2)) = q11EdgeS004G035082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01AtanDown ^ 2) 3 q11EdgeS004G035082P01AtanP3 q11EdgeS004G035082P01AtanP4 q11EdgeS004G035082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_414fffcfb55d7a48 : q11EdgeS004G035082P01AtanP5 = N3.frac (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanP5_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP5 = N3.frac (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_414fffcfb55d7a48
  have hBridge2 : q11EdgeS004G035082P01AtanP4 = N3.frac (8751759511240195406106188118316805170454208728122103749717924067716243649281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1c95d91f58e82298
  have hBridge3 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge10 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8751759511240195406106188118316805170454208728122103749717924067716243649281 : Int) * (9672168277060494529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01AtanP4 * (q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P01AtanP4 * (q11EdgeS004G035082P01AtanDown ^ 2)) = q11EdgeS004G035082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01AtanDown ^ 2) 4 q11EdgeS004G035082P01AtanP4 q11EdgeS004G035082P01AtanP5 q11EdgeS004G035082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c583c8570e55b125 : q11EdgeS004G035082P01AtanP6 = N3.frac (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanP6_exact : (q11EdgeS004G035082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P01AtanP6 = N3.frac (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c583c8570e55b125
  have hBridge2 : q11EdgeS004G035082P01AtanP5 = N3.frac (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_414fffcfb55d7a48
  have hBridge3 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3110010977 : Int) * (-3110010977 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9672168277060494529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P01AtanDown ^ 2) = (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanDown) := pow_two q11EdgeS004G035082P01AtanDown
  have hBridge10 : (q11EdgeS004G035082P01AtanDown ^ 2) = N3.frac (9672168277060494529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84648490713079876503775150638338483179859746742850521743599888586888171361512660324049495283649 : Int) * (9672168277060494529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P01AtanP5 * (q11EdgeS004G035082P01AtanDown ^ 2)) = N3.frac (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P01AtanP5 * (q11EdgeS004G035082P01AtanDown ^ 2)) = q11EdgeS004G035082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P01AtanDown ^ 2) 5 q11EdgeS004G035082P01AtanP5 q11EdgeS004G035082P01AtanP6 q11EdgeS004G035082P01AtanP5_exact hBridge19
def q11EdgeS004G035082P01AtanSeries : QI := ⟨((-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153 : Rat) / (45045 * 2 ^ 494)), ((-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G035082P01AtanShifted : QI := ⟨((138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G035082P01AtanPositive : QI := ⟨((206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G035082P01AtanValue : QI := ⟨((129001423463 : Rat) / 137438953472), ((516005693853 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_01c590cf9596c2ff : q11EdgeS004G035082P01AtanSeries.lo = N3.frac (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d28004734e87095e : q11EdgeS004G035082P01AtanSeries.hi = N3.frac (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanSeries_exact : atser q11EdgeS004G035082P01AtanRatio = q11EdgeS004G035082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P01AtanRatio q11EdgeS004G035082P01AtanDown q11EdgeS004G035082P01AtanUp q11EdgeS004G035082P01AtanH0 q11EdgeS004G035082P01AtanP6 q11EdgeS004G035082P01AtanSeries
    q11EdgeS004G035082P01AtanDown_exact q11EdgeS004G035082P01AtanUp_exact q11EdgeS004G035082P01AtanH0_exact q11EdgeS004G035082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P01AtanDown = N3.frac (-3110010977) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G035082P01AtanUp = N3.frac (-12440043907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P01AtanH0 = N3.frac (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12dedfe7c680d3fc
  have hBridge7 : q11EdgeS004G035082P01AtanP6 = N3.frac (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c583c8570e55b125
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3110010977 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3110010976 rfl
  have hBridge11 : q11EdgeS004G035082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3110010977 : Int) * (8532632891657680291227097847228406121648333365332940059994163146431497152669643175486537640555820834703779183812937093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-26536581955766637432072831104733412064540314099940794846264885941330814523346835130436269377852283177174055805042335073840469861 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanH0) = N3.frac (-26536581955766637432072831104733412064540314099940794846264885941330814523346835130436269377852283177174055805042335073840469861) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082P01AtanDown) = N3.frac (3110010977) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3110010977) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3110010977 : Int) * (818734446576101061063140324013507821460307863637992930626613596601117463213878927422334065574211336192645067656321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) = N3.frac (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) / (13 : Rat)) = N3.frac (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-26536581955766637432072831104733412064540314099940794846264885941330814523346835130436269377852283177174055805042335073840469861 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanH0) - (((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) / (13 : Rat))) = N3.frac (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-26536581955766637432072831104733412064540314099940794846264885941330814523346835130436269377852283177174055805042335073840469861 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2546273116099694365767713697773346021016913625713577168497167773766925201061557163032445258896835063676963547076065973435617 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-26065616761149843635420279136723837440992393033412522318661077033562016972036884580385575253571216427597514557044991287872006902078870894997339668168343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanH0) + (((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) / (13 : Rat))) = N3.frac (-26065616761149843635420279136723837440992393033412522318661077033562016972036884580385575253571216427597514557044991287872006902078870894997339668168343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12440043907 : Int) * 274877906944 - (-3110010977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G035082P01AtanUp - q11EdgeS004G035082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-26065616761149843635420279136723837440992393033412522318661077033562016972036884580385575253571216427597514557044991287872006902078870894997339668168343 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanH0) + (((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P01AtanUp - q11EdgeS004G035082P01AtanDown)) = N3.frac (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082P01AtanSeries.lo = N3.frac (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01c590cf9596c2ff
  have hBridge53 : q11EdgeS004G035082P01AtanSeries.hi = N3.frac (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d28004734e87095e
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanH0) - (((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) / (13 : Rat))) = q11EdgeS004G035082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082P01AtanDown * q11EdgeS004G035082P01AtanH0) + (((-q11EdgeS004G035082P01AtanDown) * q11EdgeS004G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P01AtanUp - q11EdgeS004G035082P01AtanDown)) = q11EdgeS004G035082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dca4cc5d74f15fda : q11EdgeS004G035082P01AtanShifted.lo = N3.frac (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c41eebc63cd8108a : q11EdgeS004G035082P01AtanShifted.hi = N3.frac (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanShifted_exact : atanS q11EdgeS004G035082P01AtanReduced = q11EdgeS004G035082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P01AtanReduced q11EdgeS004G035082P01AtanRatio q11EdgeS004G035082P01AtanIndex q11EdgeS004G035082P01AtanSeries q11EdgeS004G035082P01AtanShifted
    q11EdgeS004G035082P01AtanIndex_exact q11EdgeS004G035082P01AtanRatio_exact q11EdgeS004G035082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P01AtanSeries.lo = N3.frac (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01c590cf9596c2ff
  have hBridge9 : q11EdgeS004G035082P01AtanSeries.hi = N3.frac (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d28004734e87095e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-26065616761149843635420296782396532011874347803668447887949002680773443167126662265758247458362859784188654371890635442938998183436252132134535576994153 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P01AtanSeries.lo) = N3.frac (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-26065616759054454813922959944097002821708222521415096712762821543937714506623003189469222648372606771315819849161180229583734263037842662654239048679063 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P01AtanSeries.hi) = N3.frac (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P01AtanShifted.lo = N3.frac (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dca4cc5d74f15fda
  have hBridge21 : q11EdgeS004G035082P01AtanShifted.hi = N3.frac (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c41eebc63cd8108a
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P01AtanSeries.lo) = q11EdgeS004G035082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P01AtanSeries.hi) = q11EdgeS004G035082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d1afae55e3b60996 : q11EdgeS004G035082P01AtanPositive.lo = N3.frac (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69ba8be69d5b54f4 : q11EdgeS004G035082P01AtanPositive.hi = N3.frac (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P01AtanPositive_exact : atanP q11EdgeS004G035082P01AtanMagnitude = q11EdgeS004G035082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P01AtanMagnitude q11EdgeS004G035082P01AtanReduced q11EdgeS004G035082P01AtanShifted q11EdgeS004G035082P01AtanPositive
    q11EdgeS004G035082P01AtanReduced_exact q11EdgeS004G035082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P01AtanMagnitude = N3.frac (103120309668010961) (75532572812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75532572812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75532572812499999 rfl
  have hInt7 : (1 : Int) * 75532572812500000 < (103120309668010961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27587736855510960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082P01AtanShifted.lo = N3.frac (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dca4cc5d74f15fda
  have hBridge24 : q11EdgeS004G035082P01AtanShifted.hi = N3.frac (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c41eebc63cd8108a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (138902607195880783526488298635978168084084761888678388088475732569654071595146871416698386884736472329872792927602164944419523903293962819900458243743707226785392675609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P01AtanShifted.hi) = N3.frac (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (138902607195680951676073904141707110867700684596060510248935021176116704478167348353160330370028631711160221201215162645567320740397293686229309870358523463981589017831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P01AtanShifted.lo) = N3.frac (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082P01AtanPositive.lo = N3.frac (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1afae55e3b60996
  have hBridge46 : q11EdgeS004G035082P01AtanPositive.hi = N3.frac (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69ba8be69d5b54f4
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P01AtanShifted.hi) = q11EdgeS004G035082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P01AtanShifted.lo) = q11EdgeS004G035082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082P01AtanValue_exact : atanI q11EdgeS004G035082P01AtanArgument = q11EdgeS004G035082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P01AtanArgument q11EdgeS004G035082P01AtanMagnitude q11EdgeS004G035082P01AtanPositive q11EdgeS004G035082P01AtanValue
    q11EdgeS004G035082P01AtanMagnitude_exact q11EdgeS004G035082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P01AtanArgument = N3.frac (103120309668010961) (75532572812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75532572812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75532572812499999 rfl
  have hInt7 : (0 : Int) * 75532572812500000 ≤ (103120309668010961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103120309668010961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P01AtanPositive.lo = N3.frac (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1afae55e3b60996
  have hBridge10 : q11EdgeS004G035082P01AtanPositive.hi = N3.frac (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69ba8be69d5b54f4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1032011387704 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133822785930020815887007106343304055905171507242685437912007691718950651590617979360575001047760364729510587602149216085242602819589482576866132055275036313280741113856 rfl
  have hInt13 : (206228745026986480773693695621373565018258213458541415213332242106725745446379888038037815291177090317927009286273085490608391566408103592773488553785378411491615257831 : Int) * 1099511627776 < ((1032011387704 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85894656959016481085780467431747781973649747970351476916821566478431957745532555574298730846763066271886918823419160990265919156150424941292994472724963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P01AtanPositive.lo) = N3.frac (1032011387704) 1099511627776 := root129_rdn_cert (1032011387704 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1032011387706 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133822787379513965860130531819764410928796861366390310389646998392135304770223958104926240043948493604896799917215725194126975616524341069193306495044085240030480564223 rfl
  have hInt17 : (206228745027186312625206677330089808719506228620034552242267059776328297137503557392562784852565683611313949672132704944467582261432614611822179537049261711886214548249 : Int) * 1099511627776 ≤ (1032011387706 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85894655509523331112657041955287426950024393846646604439182259805247304565926576829947491850574937396500706508352651881381546359215566448965820032955914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G035082P01AtanPositive.hi) = N3.frac (1032011387706) 1099511627776 := root129_rup_cert (1032011387706 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P01AtanValue.lo = N3.frac (129001423463) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G035082P01AtanValue.hi = N3.frac (516005693853) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1032011387704 : Int) * 137438953472 = (129001423463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P01AtanPositive.lo) = q11EdgeS004G035082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1032011387706 : Int) * 549755813888 = (516005693853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P01AtanPositive.hi) = q11EdgeS004G035082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P01 : EV := ⟨⟨((326280056321 : Rat) / 1099511627776), ((20392503531 : Rat) / 68719476736)⟩, ⟨((1163691373005 : Rat) / 2199023255552), ((145461421657 : Rat) / 274877906944)⟩, ⟨((129001423463 : Rat) / 137438953472), ((516005693853 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G035082P01AtU_exact : edge q11EdgeS004G035082P01U q11EdgeS004G035082Y = q11EdgeS004G035082P01 := by
  refine q11Edge082_exact q11EdgeS004G035082P01U q11EdgeS004G035082Y q11EdgeS004G035082P01LogArgument q11EdgeS004G035082P01AtanArgument q11EdgeS004G035082P01LogValue q11EdgeS004G035082P01AtanValue q11EdgeS004G035082P01
    q11EdgeS004G035082P01LogArgument_exact q11EdgeS004G035082P01AtanArgument_exact q11EdgeS004G035082P01LogValue_exact q11EdgeS004G035082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P01U = N3.frac (721842167676076727) (527093882947302500) := rfl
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
  have hInt17 : 0 < (527093882947302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527093882947302499 rfl
  have hInt18 : (0 : Int) * 527093882947302500 ≤ (721842167676076727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721842167676076727 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P01LogValue.lo = N3.frac (1163691373005) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082P01LogValue.hi = N3.frac (145461421657) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1163691373005 : Int) * (2199023255552 : Int) = (1163691373005 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) = N3.frac (1163691373005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (145461421657 : Int) * (274877906944 : Int) = (145461421657 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) = N3.frac (145461421657) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P01AtanValue.lo = N3.frac (129001423463) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G035082P01AtanValue.hi = N3.frac (516005693853) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1163691373005 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1035331882547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1035331882547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (721842167676076727 : Int) * (-1035331882547 : Int) * (1159091706460321960406548480000 : Int) = (-747346210361879749860124183669 : Int) * 527093882947302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) - (1 : Rat))) = N3.frac (-747346210361879749860124183669) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (129001423463 : Int) * (3622161582688506126270464 : Int) = (3410333293722317689890625 : Int) * 210837553178921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.lo) = N3.frac (3410333293722317689890625) (3622161582688506126270464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-747346210361879749860124183669 : Int) * 3622161582688506126270464 + (3410333293722317689890625 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (343960443629261910904875816331 : Int) * 1159091706460321960406548480000 * 3622161582688506126270464 := rfl
  have hBridge57 : ((q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.lo)) = N3.frac (343960443629261910904875816331) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((145461421657 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-129416485287 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) - (1 : Rat)) = N3.frac (-129416485287) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (527093882947302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (144886463307540245050818560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (721842167676076727 : Int) * (-129416485287 : Int) * (144886463307540245050818560000 : Int) = (-93418276272587170721678615649 : Int) * 527093882947302500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) - (1 : Rat))) = N3.frac (-93418276272587170721678615649) (144886463307540245050818560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (516005693853 : Int) * (14488646330754024505081856 : Int) = (13641333174915707160046875 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.hi) = N3.frac (13641333174915707160046875) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (144886463307540245050818560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (144886463307540245050818560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-93418276272587170721678615649 : Int) * 14488646330754024505081856 + (13641333174915707160046875 : Int) * 144886463307540245050818560000) * (144886463307540245050818560000 : Int) = (42995055476569900878790134351 : Int) * 144886463307540245050818560000 * 14488646330754024505081856 := rfl
  have hBridge77 : ((q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.hi)) = N3.frac (42995055476569900878790134351) (144886463307540245050818560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (326280056321 : Int) * 1159091706460321960406548480000 ≤ (343960443629261910904875816331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287003931214523797617671929856 rfl
  have hInt80 : (343960443629261910904875816331 : Int) * 1099511627776 < ((326280056321 : Int)+1) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872087775245798162788876550143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.lo))) = N3.frac (326280056321) 1099511627776 := root129_rdn_cert (326280056321 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (144886463307540245050818560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((326280056496 : Int)-1) * 144886463307540245050818560000 < (42995055476569900878790134351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17819429618289590963196133375 rfl
  have hInt84 : (42995055476569900878790134351 : Int) * 1099511627776 ≤ (326280056496 : Int) * 144886463307540245050818560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127067033689250654087622426624 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.hi))) = N3.frac (326280056496) 1099511627776 := root129_rup_cert (326280056496 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P01.g.lo = N3.frac (326280056321) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (326280056321 : Int) * 1099511627776 = (326280056321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.lo))) = q11EdgeS004G035082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P01.g.hi = N3.frac (20392503531) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (326280056496 : Int) * 68719476736 = (20392503531 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P01AtanValue.hi))) = q11EdgeS004G035082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P01.l.lo = N3.frac (1163691373005) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1163691373005 : Int) * 2199023255552 = (1163691373005 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.lo) = q11EdgeS004G035082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P01.l.hi = N3.frac (145461421657) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (145461421657 : Int) * 274877906944 = (145461421657 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P01LogValue.hi) = q11EdgeS004G035082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P01.a.lo = N3.frac (129001423463) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (129001423463 : Int) * 137438953472 = (129001423463 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G035082P01AtanValue.lo = q11EdgeS004G035082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P01.a.hi = N3.frac (516005693853) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (516005693853 : Int) * 549755813888 = (516005693853 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G035082P01AtanValue.hi = q11EdgeS004G035082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P01_exact : edge (q11EdgeS004G035082X - pinnedEdge 1) q11EdgeS004G035082Y = q11EdgeS004G035082P01 := by
  rw [q11EdgeS004G035082P01U_exact]
  exact q11EdgeS004G035082P01AtU_exact

end Li2Lean.P0.Q11Data
end
