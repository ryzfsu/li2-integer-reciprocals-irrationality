/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P03U : Rat := ((2220132530000862396591 : Rat) / 1258536468007143451250)
def q11EdgeS002G027082P03LogArgument : Rat := ((4984946065613356385326037404187880168421281 : Rat) / 1583914041303895611811061398895761126562500)
def q11EdgeS002G027082P03AtanArgument : Rat := ((740044176666954132197 : Rat) / 78851206462500000000)
theorem q11EdgeS002G027082P03U_exact : q11EdgeS002G027082X - pinnedEdge 3 = q11EdgeS002G027082P03U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (20 : Int) * 5034145872028573805000) * (1258536468007143451250 : Int) = (2220132530000862396591 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 3) = N3.frac (2220132530000862396591) (1258536468007143451250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P03U = N3.frac (2220132530000862396591) (1258536468007143451250) := rfl
  have hInt9 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2220132530000862396591 : Int) * 1258536468007143451250 = (2220132530000862396591 : Int) * 1258536468007143451250 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 3) = q11EdgeS002G027082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P03LogArgument_exact : q11EdgeS002G027082P03U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P03LogArgument := by
  have hBridge1 : q11EdgeS002G027082P03U = N3.frac (2220132530000862396591) (1258536468007143451250) := rfl
  have hInt2 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220132530000862396591 : Int) * (2220132530000862396591 : Int) * (1583914041303895611811061398895761126562500 : Int) = (4928988450768030169450881154187880168421281 : Int) * 1258536468007143451250 * 1258536468007143451250 := rfl
  have hBridge6 : (q11EdgeS002G027082P03U * q11EdgeS002G027082P03U) = N3.frac (4928988450768030169450881154187880168421281) (1583914041303895611811061398895761126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03U ^ 2) = (q11EdgeS002G027082P03U * q11EdgeS002G027082P03U) := pow_two q11EdgeS002G027082P03U
  have hBridge8 : (q11EdgeS002G027082P03U ^ 2) = N3.frac (4928988450768030169450881154187880168421281) (1583914041303895611811061398895761126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4928988450768030169450881154187880168421281 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 1583914041303895611811061398895761126562500) * (1583914041303895611811061398895761126562500 : Int) = (4984946065613356385326037404187880168421281 : Int) * 1583914041303895611811061398895761126562500 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P03U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (4984946065613356385326037404187880168421281) (1583914041303895611811061398895761126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P03LogArgument = N3.frac (4984946065613356385326037404187880168421281) (1583914041303895611811061398895761126562500) := rfl
  have hInt23 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4984946065613356385326037404187880168421281 : Int) * 1583914041303895611811061398895761126562500 = (4984946065613356385326037404187880168421281 : Int) * 1583914041303895611811061398895761126562500 := rfl
  have hBridge26 : ((q11EdgeS002G027082P03U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P03AtanArgument_exact : q11EdgeS002G027082P03U / q11EdgeS002G027082Y = q11EdgeS002G027082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P03U = N3.frac (2220132530000862396591) (1258536468007143451250) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78851206462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2220132530000862396591 : Int) * 1006829174405714761 * (78851206462500000000 : Int) = (740044176666954132197 : Int) * 1258536468007143451250 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P03U / q11EdgeS002G027082Y) = N3.frac (740044176666954132197) (78851206462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P03AtanArgument = N3.frac (740044176666954132197) (78851206462500000000) := rfl
  have hInt10 : (78851206462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (78851206462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (740044176666954132197 : Int) * 78851206462500000000 = (740044176666954132197 : Int) * 78851206462500000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P03U / q11EdgeS002G027082Y) = q11EdgeS002G027082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P03LogK : Int := 2
def q11EdgeS002G027082P03LogDown : Rat := ((432552368693 : Rat) / 549755813888)
def q11EdgeS002G027082P03LogUp : Rat := ((865104737387 : Rat) / 1099511627776)
def q11EdgeS002G027082P03LogY : Rat := ((-117203445195 : Rat) / 982308182581)
theorem q11EdgeS002G027082P03LogK_exact : logRed q11EdgeS002G027082P03LogArgument = q11EdgeS002G027082P03LogK := by
  have hBridge1 : q11EdgeS002G027082P03LogArgument = N3.frac (4984946065613356385326037404187880168421281) (1583914041303895611811061398895761126562500) := rfl
  have hInt2 : (1583914041303895611811061398895761126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14945222973864363667179450066579222150121 : Int) * 4984946065613356385326037404187880168421281 + (-47036094459993137180891861599567243443650 : Int) * 1583914041303895611811061398895761126562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P03LogArgument.num = (4984946065613356385326037404187880168421281 : Int) ∧ q11EdgeS002G027082P03LogArgument.den = (1583914041303895611811061398895761126562500 : Nat) := N3.canonical hInt2 (14945222973864363667179450066579222150121) (-47036094459993137180891861599567243443650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4984946065613356385326037404187880168421281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4984946065613356385326037404187880168421281 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4984946065613356385326037404187880168421281 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1583914041303895611811061398895761126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1583914041303895611811061398895761126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1583914041303895611811061398895761126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3167828082607791223622122797791522253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4984946065613356385326037404187880168421281 : Int) * 1 * (3167828082607791223622122797791522253125000 : Int) = (4984946065613356385326037404187880168421281 : Int) * 1583914041303895611811061398895761126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P03LogArgument / pow2z (1 : Int)) = N3.frac (4984946065613356385326037404187880168421281) (3167828082607791223622122797791522253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3167828082607791223622122797791522253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3167828082607791223622122797791522253124999 rfl
  have hInt41 : (4 : Int) * 3167828082607791223622122797791522253125000 < (4984946065613356385326037404187880168421281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2283525866408904261489621021397551492763842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4984946065613356385326037404187880168421281 : Int) - (Nat.log2 1583914041303895611811061398895761126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G027082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G027082P03LogDown_exact : rdn (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK) = q11EdgeS002G027082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogArgument = N3.frac (4984946065613356385326037404187880168421281) (1583914041303895611811061398895761126562500) := rfl
  have hInt10 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4984946065613356385326037404187880168421281 : Int) * 1 * (6335656165215582447244245595583044506250000 : Int) = (4984946065613356385326037404187880168421281 : Int) * 1583914041303895611811061398895761126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK) = N3.frac (4984946065613356385326037404187880168421281) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6335656165215582447244245595583044506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865104737386 : Int) * 6335656165215582447244245595583044506250000 ≤ (4984946065613356385326037404187880168421281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1290097978370581387920884177955418766601056 rfl
  have hInt18 : (4984946065613356385326037404187880168421281 : Int) * 1099511627776 < ((865104737386 : Int)+1) * 6335656165215582447244245595583044506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5045558186845001059323361417627625739648943 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK)) = N3.frac (865104737386) 1099511627776 := root129_rdn_cert (865104737386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P03LogDown = N3.frac (432552368693) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865104737386 : Int) * 549755813888 = (432552368693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK)) = q11EdgeS002G027082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P03LogUp_exact : rup (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK) = q11EdgeS002G027082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogArgument = N3.frac (4984946065613356385326037404187880168421281) (1583914041303895611811061398895761126562500) := rfl
  have hInt10 : (1583914041303895611811061398895761126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4984946065613356385326037404187880168421281 : Int) * 1 * (6335656165215582447244245595583044506250000 : Int) = (4984946065613356385326037404187880168421281 : Int) * 1583914041303895611811061398895761126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK) = N3.frac (4984946065613356385326037404187880168421281) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6335656165215582447244245595583044506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865104737387 : Int)-1) * 6335656165215582447244245595583044506250000 < (4984946065613356385326037404187880168421281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290097978370581387920884177955418766601055 rfl
  have hInt18 : (4984946065613356385326037404187880168421281 : Int) * 1099511627776 ≤ (865104737387 : Int) * 6335656165215582447244245595583044506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5045558186845001059323361417627625739648944 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK)) = N3.frac (865104737387) 1099511627776 := root129_rup_cert (865104737387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P03LogUp = N3.frac (865104737387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865104737387 : Int) * 1099511627776 = (865104737387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P03LogArgument / pow2z q11EdgeS002G027082P03LogK)) = q11EdgeS002G027082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P03LogY_exact : logCoordinate q11EdgeS002G027082P03LogDown = q11EdgeS002G027082P03LogY := by
  have hBridge1 : q11EdgeS002G027082P03LogDown = N3.frac (432552368693) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((432552368693 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-117203445195 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P03LogDown - (1 : Rat)) = N3.frac (-117203445195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((432552368693 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (982308182581 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P03LogDown + (1 : Rat)) = N3.frac (982308182581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-117203445195 : Int) * 549755813888 * (982308182581 : Int) = (-117203445195 : Int) * 549755813888 * (982308182581 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P03LogDown - (1 : Rat)) / (q11EdgeS002G027082P03LogDown + (1 : Rat))) = N3.frac (-117203445195) (982308182581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P03LogDown = ((q11EdgeS002G027082P03LogDown - (1 : Rat)) / (q11EdgeS002G027082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P03LogDown = N3.frac (-117203445195) (982308182581) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt23 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-117203445195 : Int) * 982308182581 = (-117203445195 : Int) * 982308182581 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P03LogDown = q11EdgeS002G027082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P03LogH0 : Rat := ((64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652 : Rat) / 64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677)
def q11EdgeS002G027082P03LogH1 : Rat := ((67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037 : Rat) / 200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271)
def q11EdgeS002G027082P03LogH2 : Rat := ((69890811997809313701295628010664849738753009164758687919734124609795842912 : Rat) / 345897401769108044325130285144767878592759655324421638997267914956296870185)
def q11EdgeS002G027082P03LogH3 : Rat := ((10356699341551559591059736500448535571315219530631 : Rat) / 71693828400872114531499190545537176156461124707517)
def q11EdgeS002G027082P03LogH4 : Rat := ((10737852849311655867329396 : Rat) / 95528007190993135950334539)
def q11EdgeS002G027082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P03LogP1 : Rat := ((13736647565577368588025 : Rat) / 964929365565587231821561)
def q11EdgeS002G027082P03LogP2 : Rat := ((188695486340882646842935563304687982173400625 : Rat) / 931088680530806682227262214877106183850144476721)
def q11EdgeS002G027082P03LogP3 : Rat := ((2592043393079923217221091830761175953538292806306370814568902515625 : Rat) / 898434809789891024221117623752643840500674429414082179213682895990381481)
def q11EdgeS002G027082P03LogP4 : Rat := ((35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625 : Rat) / 866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841)
def q11EdgeS002G027082P03LogP5 : Rat := ((489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625 : Rat) / 836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801)
def q11EdgeS002G027082P03LogP6 : Rat := ((6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625 : Rat) / 807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361)
theorem q11EdgeS002G027082P03LogH6_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 6 0 = q11EdgeS002G027082P03LogH6 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P03LogH5_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 5 1 = q11EdgeS002G027082P03LogH5 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13736647565577368588025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 964929365565587231821561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH6)) = q11EdgeS002G027082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 5 0 q11EdgeS002G027082P03LogH6 q11EdgeS002G027082P03LogH5 q11EdgeS002G027082P03LogH6_exact hBridge32
theorem q11EdgeS002G027082P03LogH4_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 4 2 = q11EdgeS002G027082P03LogH4 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH4 = N3.frac (10737852849311655867329396) (95528007190993135950334539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10614223021221459550037171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13736647565577368588025 : Int) * (1 : Int) * (10614223021221459550037171 : Int) = (13736647565577368588025 : Int) * 964929365565587231821561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH5) = N3.frac (13736647565577368588025) (10614223021221459550037171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10614223021221459550037171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95528007190993135950334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10614223021221459550037171 + (13736647565577368588025 : Int) * 9) * (95528007190993135950334539 : Int) = (10737852849311655867329396 : Int) * 9 * 10614223021221459550037171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH5)) = N3.frac (10737852849311655867329396) (95528007190993135950334539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95528007190993135950334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95528007190993135950334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10737852849311655867329396 : Int) * 95528007190993135950334539 = (10737852849311655867329396 : Int) * 95528007190993135950334539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH5)) = q11EdgeS002G027082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 4 1 q11EdgeS002G027082P03LogH5 q11EdgeS002G027082P03LogH4 q11EdgeS002G027082P03LogH5_exact hBridge32
theorem q11EdgeS002G027082P03LogH3_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 3 3 = q11EdgeS002G027082P03LogH3 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH3 = N3.frac (10356699341551559591059736500448535571315219530631) (71693828400872114531499190545537176156461124707517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P03LogH4 = N3.frac (10737852849311655867329396) (95528007190993135950334539) := rfl
  have hInt19 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95528007190993135950334539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10241975485838873504499884363648168022351589243931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13736647565577368588025 : Int) * (10737852849311655867329396 : Int) * (10241975485838873504499884363648168022351589243931 : Int) = (16389122244669440937121733828623935566232898100 : Int) * 964929365565587231821561 * 95528007190993135950334539 := rfl
  have hBridge23 : ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH4) = N3.frac (16389122244669440937121733828623935566232898100) (10241975485838873504499884363648168022351589243931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10241975485838873504499884363648168022351589243931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71693828400872114531499190545537176156461124707517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10241975485838873504499884363648168022351589243931 + (16389122244669440937121733828623935566232898100 : Int) * 7) * (71693828400872114531499190545537176156461124707517 : Int) = (10356699341551559591059736500448535571315219530631 : Int) * 7 * 10241975485838873504499884363648168022351589243931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH4)) = N3.frac (10356699341551559591059736500448535571315219530631) (71693828400872114531499190545537176156461124707517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71693828400872114531499190545537176156461124707517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71693828400872114531499190545537176156461124707517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10356699341551559591059736500448535571315219530631 : Int) * 71693828400872114531499190545537176156461124707517 = (10356699341551559591059736500448535571315219530631 : Int) * 71693828400872114531499190545537176156461124707517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH4)) = q11EdgeS002G027082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 3 2 q11EdgeS002G027082P03LogH4 q11EdgeS002G027082P03LogH3 q11EdgeS002G027082P03LogH4_exact hBridge32
theorem q11EdgeS002G027082P03LogH2_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 2 4 = q11EdgeS002G027082P03LogH2 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH2 = N3.frac (69890811997809313701295628010664849738753009164758687919734124609795842912) (345897401769108044325130285144767878592759655324421638997267914956296870185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P03LogH3 = N3.frac (10356699341551559591059736500448535571315219530631) (71693828400872114531499190545537176156461124707517) := rfl
  have hInt19 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71693828400872114531499190545537176156461124707517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69179480353821608865026057028953575718551931064884327799453582991259374037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13736647565577368588025 : Int) * (10356699341551559591059736500448535571315219530631 : Int) * (69179480353821608865026057028953575718551931064884327799453582991259374037 : Int) = (142266328797540967253914196342254804040215619974872024056108323707293775 : Int) * 964929365565587231821561 * 71693828400872114531499190545537176156461124707517 := rfl
  have hBridge23 : ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH3) = N3.frac (142266328797540967253914196342254804040215619974872024056108323707293775) (69179480353821608865026057028953575718551931064884327799453582991259374037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69179480353821608865026057028953575718551931064884327799453582991259374037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345897401769108044325130285144767878592759655324421638997267914956296870185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69179480353821608865026057028953575718551931064884327799453582991259374037 + (142266328797540967253914196342254804040215619974872024056108323707293775 : Int) * 5) * (345897401769108044325130285144767878592759655324421638997267914956296870185 : Int) = (69890811997809313701295628010664849738753009164758687919734124609795842912 : Int) * 5 * 69179480353821608865026057028953575718551931064884327799453582991259374037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH3)) = N3.frac (69890811997809313701295628010664849738753009164758687919734124609795842912) (345897401769108044325130285144767878592759655324421638997267914956296870185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345897401769108044325130285144767878592759655324421638997267914956296870185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345897401769108044325130285144767878592759655324421638997267914956296870185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69890811997809313701295628010664849738753009164758687919734124609795842912 : Int) * 345897401769108044325130285144767878592759655324421638997267914956296870185 = (69890811997809313701295628010664849738753009164758687919734124609795842912 : Int) * 345897401769108044325130285144767878592759655324421638997267914956296870185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH3)) = q11EdgeS002G027082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 2 3 q11EdgeS002G027082P03LogH3 q11EdgeS002G027082P03LogH2 q11EdgeS002G027082P03LogH3_exact hBridge32
theorem q11EdgeS002G027082P03LogH1_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 1 5 = q11EdgeS002G027082P03LogH1 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH1 = N3.frac (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037) (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P03LogH2 = N3.frac (69890811997809313701295628010664849738753009164758687919734124609795842912) (345897401769108044325130285144767878592759655324421638997267914956296870185) := rfl
  have hInt19 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345897401769108044325130285144767878592759655324421638997267914956296870185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66753312087970091157579991002303135571195345718931358863578644515717416888121868165262164140211757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13736647565577368588025 : Int) * (69890811997809313701295628010664849738753009164758687919734124609795842912 : Int) * (66753312087970091157579991002303135571195345718931358863578644515717416888121868165262164140211757 : Int) = (192013090497186570765663923740551289110511122682933545850177457300525431348722907837123228865760 : Int) * 964929365565587231821561 * 345897401769108044325130285144767878592759655324421638997267914956296870185 := rfl
  have hBridge23 : ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH2) = N3.frac (192013090497186570765663923740551289110511122682933545850177457300525431348722907837123228865760) (66753312087970091157579991002303135571195345718931358863578644515717416888121868165262164140211757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66753312087970091157579991002303135571195345718931358863578644515717416888121868165262164140211757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66753312087970091157579991002303135571195345718931358863578644515717416888121868165262164140211757 + (192013090497186570765663923740551289110511122682933545850177457300525431348722907837123228865760 : Int) * 3) * (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 : Int) = (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037 : Int) * 3 * 66753312087970091157579991002303135571195345718931358863578644515717416888121868165262164140211757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH2)) = N3.frac (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037) (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037 : Int) * 200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 = (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037 : Int) * 200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH2)) = q11EdgeS002G027082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 1 4 q11EdgeS002G027082P03LogH2 q11EdgeS002G027082P03LogH1 q11EdgeS002G027082P03LogH2_exact hBridge32
theorem q11EdgeS002G027082P03LogH0_exact : hsum (q11EdgeS002G027082P03LogY ^ 2) 0 6 = q11EdgeS002G027082P03LogH0 := by
  have hBridge1 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt2 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge6 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge8 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P03LogH0 = N3.frac (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652) (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P03LogH1 = N3.frac (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037) (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271) := rfl
  have hInt19 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13736647565577368588025 : Int) * (67329351359461650869876982773524789438526879086980159501129176887618993182168036888773533826809037 : Int) * (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) = (308293190147950726219875758284120877285758408942557709309652452765373987532105069182253866781746259675206404527999993975 : Int) * 964929365565587231821561 * 200259936263910273472739973006909406713586037156794076590735933547152250664365604495786492420635271 := rfl
  have hBridge23 : ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH1) = N3.frac (308293190147950726219875758284120877285758408942557709309652452765373987532105069182253866781746259675206404527999993975) (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 + (308293190147950726219875758284120877285758408942557709309652452765373987532105069182253866781746259675206404527999993975 : Int) * 1) * (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) = (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652 : Int) * 1 * 64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH1)) = N3.frac (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652) (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652 : Int) * 64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 = (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652 : Int) * 64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P03LogY ^ 2) * q11EdgeS002G027082P03LogH1)) = q11EdgeS002G027082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 0 5 q11EdgeS002G027082P03LogH1 q11EdgeS002G027082P03LogH0 q11EdgeS002G027082P03LogH1_exact hBridge32
theorem q11EdgeS002G027082P03LogP0_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P03LogP0 := by
  have hBridge1 : q11EdgeS002G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P03LogP1_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P03LogP1 := by
  have hBridge1 : q11EdgeS002G027082P03LogP1 = N3.frac (13736647565577368588025) (964929365565587231821561) := rfl
  have hBridge2 : q11EdgeS002G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt4 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge8 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge10 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13736647565577368588025 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 1 * 964929365565587231821561 := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogP0 * (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13736647565577368588025 : Int) * 964929365565587231821561 = (13736647565577368588025 : Int) * 964929365565587231821561 := rfl
  have hBridge19 : (q11EdgeS002G027082P03LogP0 * (q11EdgeS002G027082P03LogY ^ 2)) = q11EdgeS002G027082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 0 q11EdgeS002G027082P03LogP0 q11EdgeS002G027082P03LogP1 q11EdgeS002G027082P03LogP0_exact hBridge19
theorem q11EdgeS002G027082P03LogP2_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P03LogP2 := by
  have hBridge1 : q11EdgeS002G027082P03LogP2 = N3.frac (188695486340882646842935563304687982173400625) (931088680530806682227262214877106183850144476721) := rfl
  have hBridge2 : q11EdgeS002G027082P03LogP1 = N3.frac (13736647565577368588025) (964929365565587231821561) := rfl
  have hBridge3 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt4 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge8 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge10 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge9.trans hBridge8
  have hInt11 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (931088680530806682227262214877106183850144476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13736647565577368588025 : Int) * (13736647565577368588025 : Int) * (931088680530806682227262214877106183850144476721 : Int) = (188695486340882646842935563304687982173400625 : Int) * 964929365565587231821561 * 964929365565587231821561 := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogP1 * (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (188695486340882646842935563304687982173400625) (931088680530806682227262214877106183850144476721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931088680530806682227262214877106183850144476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (931088680530806682227262214877106183850144476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188695486340882646842935563304687982173400625 : Int) * 931088680530806682227262214877106183850144476721 = (188695486340882646842935563304687982173400625 : Int) * 931088680530806682227262214877106183850144476721 := rfl
  have hBridge19 : (q11EdgeS002G027082P03LogP1 * (q11EdgeS002G027082P03LogY ^ 2)) = q11EdgeS002G027082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 1 q11EdgeS002G027082P03LogP1 q11EdgeS002G027082P03LogP2 q11EdgeS002G027082P03LogP1_exact hBridge19
theorem q11EdgeS002G027082P03LogP3_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P03LogP3 := by
  have hBridge1 : q11EdgeS002G027082P03LogP3 = N3.frac (2592043393079923217221091830761175953538292806306370814568902515625) (898434809789891024221117623752643840500674429414082179213682895990381481) := rfl
  have hBridge2 : q11EdgeS002G027082P03LogP2 = N3.frac (188695486340882646842935563304687982173400625) (931088680530806682227262214877106183850144476721) := rfl
  have hBridge3 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt4 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge8 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge10 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge9.trans hBridge8
  have hInt11 : (931088680530806682227262214877106183850144476721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898434809789891024221117623752643840500674429414082179213682895990381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188695486340882646842935563304687982173400625 : Int) * (13736647565577368588025 : Int) * (898434809789891024221117623752643840500674429414082179213682895990381481 : Int) = (2592043393079923217221091830761175953538292806306370814568902515625 : Int) * 931088680530806682227262214877106183850144476721 * 964929365565587231821561 := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogP2 * (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (2592043393079923217221091830761175953538292806306370814568902515625) (898434809789891024221117623752643840500674429414082179213682895990381481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898434809789891024221117623752643840500674429414082179213682895990381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898434809789891024221117623752643840500674429414082179213682895990381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2592043393079923217221091830761175953538292806306370814568902515625 : Int) * 898434809789891024221117623752643840500674429414082179213682895990381481 = (2592043393079923217221091830761175953538292806306370814568902515625 : Int) * 898434809789891024221117623752643840500674429414082179213682895990381481 := rfl
  have hBridge19 : (q11EdgeS002G027082P03LogP2 * (q11EdgeS002G027082P03LogY ^ 2)) = q11EdgeS002G027082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 2 q11EdgeS002G027082P03LogP2 q11EdgeS002G027082P03LogP3 q11EdgeS002G027082P03LogP2_exact hBridge19
theorem q11EdgeS002G027082P03LogP4_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P03LogP4 := by
  have hBridge1 : q11EdgeS002G027082P03LogP4 = N3.frac (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625) (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841) := rfl
  have hBridge2 : q11EdgeS002G027082P03LogP3 = N3.frac (2592043393079923217221091830761175953538292806306370814568902515625) (898434809789891024221117623752643840500674429414082179213682895990381481) := rfl
  have hBridge3 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt4 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge8 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge10 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge9.trans hBridge8
  have hInt11 : (898434809789891024221117623752643840500674429414082179213682895990381481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2592043393079923217221091830761175953538292806306370814568902515625 : Int) * (13736647565577368588025 : Int) * (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 : Int) = (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625 : Int) * 898434809789891024221117623752643840500674429414082179213682895990381481 * 964929365565587231821561 := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogP3 * (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625) (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625 : Int) * 866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 = (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625 : Int) * 866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 := rfl
  have hBridge19 : (q11EdgeS002G027082P03LogP3 * (q11EdgeS002G027082P03LogY ^ 2)) = q11EdgeS002G027082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 3 q11EdgeS002G027082P03LogP3 q11EdgeS002G027082P03LogP4 q11EdgeS002G027082P03LogP3_exact hBridge19
theorem q11EdgeS002G027082P03LogP5_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P03LogP5 := by
  have hBridge1 : q11EdgeS002G027082P03LogP5 = N3.frac (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625) (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801) := rfl
  have hBridge2 : q11EdgeS002G027082P03LogP4 = N3.frac (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625) (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841) := rfl
  have hBridge3 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt4 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge8 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge10 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge9.trans hBridge8
  have hInt11 : (866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35605986565422229546189162487569256913283785433288412414281105398752247047645276750390625 : Int) * (13736647565577368588025 : Int) * (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 : Int) = (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625 : Int) * 866926131012598586462077805224716046379160334012095569656865513191135284261322963185222910911841 * 964929365565587231821561 := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogP4 * (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625) (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625 : Int) * 836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 = (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625 : Int) * 836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 := rfl
  have hBridge19 : (q11EdgeS002G027082P03LogP4 * (q11EdgeS002G027082P03LogY ^ 2)) = q11EdgeS002G027082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 4 q11EdgeS002G027082P03LogP4 q11EdgeS002G027082P03LogP5 q11EdgeS002G027082P03LogP4_exact hBridge19
theorem q11EdgeS002G027082P03LogP6_exact : (q11EdgeS002G027082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P03LogP6 := by
  have hBridge1 : q11EdgeS002G027082P03LogP6 = N3.frac (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625) (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361) := rfl
  have hBridge2 : q11EdgeS002G027082P03LogP5 = N3.frac (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625) (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801) := rfl
  have hBridge3 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hInt4 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge8 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge10 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge9.trans hBridge8
  have hInt11 : (836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489106888673887760881045365875288249011724285804584869395095111209505771614828719331699420043511520523447265625 : Int) * (13736647565577368588025 : Int) * (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 : Int) = (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625 : Int) * 836522481590215911667941892928521116593929315502559089546558104454826727519405127980817351227276228368767756213914003801 * 964929365565587231821561 := rfl
  have hBridge15 : (q11EdgeS002G027082P03LogP5 * (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625) (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625 : Int) * 807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 = (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625 : Int) * 807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 := rfl
  have hBridge19 : (q11EdgeS002G027082P03LogP5 * (q11EdgeS002G027082P03LogY ^ 2)) = q11EdgeS002G027082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03LogY ^ 2) 5 q11EdgeS002G027082P03LogP5 q11EdgeS002G027082P03LogP6 q11EdgeS002G027082P03LogP5_exact hBridge19
def q11EdgeS002G027082P03LogPositive : QI := ⟨((630307992293 : Rat) / 549755813888), ((1260615984593 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P03LogPositive_exact : logPos q11EdgeS002G027082P03LogArgument q11EdgeS002G027082P03LogK = q11EdgeS002G027082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P03LogArgument q11EdgeS002G027082P03LogK q11EdgeS002G027082P03LogDown q11EdgeS002G027082P03LogUp q11EdgeS002G027082P03LogY q11EdgeS002G027082P03LogH0 q11EdgeS002G027082P03LogP6 q11EdgeS002G027082P03LogPositive
    q11EdgeS002G027082P03LogDown_exact q11EdgeS002G027082P03LogUp_exact q11EdgeS002G027082P03LogY_exact q11EdgeS002G027082P03LogH0_exact q11EdgeS002G027082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03LogDown = N3.frac (432552368693) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082P03LogUp = N3.frac (865104737387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P03LogY = N3.frac (-117203445195) (982308182581) := rfl
  have hBridge7 : q11EdgeS002G027082P03LogH0 = N3.frac (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652) (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677) := rfl
  have hBridge8 : q11EdgeS002G027082P03LogP6 = N3.frac (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625) (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (432552368693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432552368692 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (982308182581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982308182580 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-117203445195 : Int) * 1 < (0 : Int) * 982308182581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117203445194 rfl
  have hBridge16 : q11EdgeS002G027082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082P03LogY) = N3.frac (117203445195) (982308182581) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-117203445195) (982308182581))
  have hInt18 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-117203445195 : Int) * (64720524272594575924651401513780246855018315702639607604394626495787032006526299923705189911282015844070323632999378286652 : Int) * (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) = (-7585468419574705619839146986800283199545710275175529166697970847651470304168616075434113907104008656169617841646155926488690682037140 : Int) * 982308182581 * 64412231082446625198431525755496125977732557293697049895084974043021658018994194854522936044500269584395117228471378292677 := rfl
  have hBridge22 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0) = N3.frac (-7585468419574705619839146986800283199545710275175529166697970847651470304168616075434113907104008656169617841646155926488690682037140) (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7585468419574705619839146986800283199545710275175529166697970847651470304168616075434113907104008656169617841646155926488690682037140 : Int) * (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) = (-15170936839149411239678293973600566399091420550351058333395941695302940608337232150868227814208017312339235683292311852977381364074280 : Int) * 1 * 63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) = N3.frac (-15170936839149411239678293973600566399091420550351058333395941695302940608337232150868227814208017312339235683292311852977381364074280) (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (792904535897994405399938335811301386478241832585049493086688108084899915528631712679369262948208248431850455615859766633303388408646588165082809602704404741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117203445195 : Int) * (6718688951609281343296857520992530412341400761620688664577570999453386762725895742615199047485377038222093037421008009784453369140625 : Int) * (792904535897994405399938335811301386478241832585049493086688108084899915528631712679369262948208248431850455615859766633303388408646588165082809602704404741 : Int) = (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * 982308182581 * 807185107442197664577756202270567092720237926018406368185981380911316417416501651576777565090158724865907954402814131426290388009790467907753361 := rfl
  have hBridge32 : ((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) = N3.frac (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875) (792904535897994405399938335811301386478241832585049493086688108084899915528631712679369262948208248431850455615859766633303388408646588165082809602704404741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (982308182581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-117203445195 : Int) * (-117203445195 : Int) * (964929365565587231821561 : Int) = (13736647565577368588025 : Int) * 982308182581 * 982308182581 := rfl
  have hBridge37 : (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) = N3.frac (13736647565577368588025) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082P03LogY ^ 2) = (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogY) := pow_two q11EdgeS002G027082P03LogY
  have hBridge39 : (q11EdgeS002G027082P03LogY ^ 2) = N3.frac (13736647565577368588025) (964929365565587231821561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 964929365565587231821561 - (13736647565577368588025 : Int) * 1) * (964929365565587231821561 : Int) = (951192718000009863233536 : Int) * 1 * 964929365565587231821561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2)) = N3.frac (951192718000009863233536) (964929365565587231821561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (792904535897994405399938335811301386478241832585049493086688108084899915528631712679369262948208248431850455615859766633303388408646588165082809602704404741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (964929365565587231821561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (781616818318382503786586085186734984394828106582370294998879508106065387293946035851457013317846006986336445178433855590089399994083651928669554307252617216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (951192718000009863233536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * 964929365565587231821561 * (781616818318382503786586085186734984394828106582370294998879508106065387293946035851457013317846006986336445178433855590089399994083651928669554307252617216 : Int) = (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * 792904535897994405399938335811301386478241832585049493086688108084899915528631712679369262948208248431850455615859766633303388408646588165082809602704404741 * (951192718000009863233536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))) = N3.frac (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875) (781616818318382503786586085186734984394828106582370294998879508106065387293946035851457013317846006986336445178433855590089399994083651928669554307252617216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (781616818318382503786586085186734984394828106582370294998879508106065387293946035851457013317846006986336445178433855590089399994083651928669554307252617216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * (390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 : Int) = (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * 1 * 781616818318382503786586085186734984394828106582370294998879508106065387293946035851457013317846006986336445178433855590089399994083651928669554307252617216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2)))) = N3.frac (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875) (390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G027082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G027082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865104737387 : Int) * 549755813888 - (432552368693 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G027082P03LogUp - q11EdgeS002G027082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865104737386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (432552368693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (865104737386 : Int) = (1 : Int) * 1099511627776 * (432552368693 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082P03LogUp - q11EdgeS002G027082P03LogDown) / q11EdgeS002G027082P03LogDown) = N3.frac (1) (865104737386) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15170936839149411239678293973600566399091420550351058333395941695302940608337232150868227814208017312339235683292311852977381364074280 : Int) * 390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 - (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * 63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337) * (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) = (-7215242323379137378739983825130275474910063977001743982705417933262256558074350903480387411501255524495822837513782653055902357534825573675588988107582636415 : Int) * 63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 * 390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) = N3.frac (-7215242323379137378739983825130275474910063977001743982705417933262256558074350903480387411501255524495822837513782653055902357534825573675588988107582636415) (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7215242323379137378739983825130275474910063977001743982705417933262256558074350903480387411501255524495822837513782653055902357534825573675588988107582636415 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816) * (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 : Int) = (16451583245555755973304208277957139767801795745701081079783572612357070123090181537366984572035128741877594586392752278550899052850903869162049375470936940442140821930458997 : Int) * 30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogK : Rat) * L2.lo)) = N3.frac (16451583245555755973304208277957139767801795745701081079783572612357070123090181537366984572035128741877594586392752278550899052850903869162049375470936940442140821930458997) (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15170936839149411239678293973600566399091420550351058333395941695302940608337232150868227814208017312339235683292311852977381364074280 : Int) * 390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 + (787453492322190412972429221077371600187226115794141643276975080460656390402282990476884307535968590263174501549564196416428204213106346435546875 : Int) * 63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337) * (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) = (-7215242323257869540922366501532521374864148750572911160873120120197602395683409819358435830967815341135283674613253779817269471286695630226770610756508417665 : Int) * 63272661650585542769608150556656292481172690030445004928842197576762164594259492325135806993653156755811719802910161359455678571259337 * 390808409159191251893293042593367492197414053291185147499439754053032693646973017925728506658923003493168222589216927795044699997041825964334777153626308608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) = N3.frac (-7215242323257869540922366501532521374864148750572911160873120120197602395683409819358435830967815341135283674613253779817269471286695630226770610756508417665) (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865104737386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7215242323257869540922366501532521374864148750572911160873120120197602395683409819358435830967815341135283674613253779817269471286695630226770610756508417665 : Int) * 865104737386 + (1 : Int) * 30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816) * (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) = (-7215242323223085027319788800995449212384035730244047493748754483014122581829078434206114086471940616041356200970582062122931588577582665129164612938954145409 : Int) * 30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 * 865104737386 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogUp - q11EdgeS002G027082P03LogDown) / q11EdgeS002G027082P03LogDown)) = N3.frac (-7215242323223085027319788800995449212384035730244047493748754483014122581829078434206114086471940616041356200970582062122931588577582665129164612938954145409) (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7215242323223085027319788800995449212384035730244047493748754483014122581829078434206114086471940616041356200970582062122931588577582665129164612938954145409 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816) * (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 : Int) = (16451583245630167533115027674522263190099080527785105071728393595507064252728942195344298738986760647059016260438636760682341444835835011695762362878703727114975006425268363 : Int) * 30092247505257726395783564279689296899200882103421256357456861062083517410816922380281095012737071268973953139369703440218441899772220599253777840829225762816 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogUp - q11EdgeS002G027082P03LogDown) / q11EdgeS002G027082P03LogDown)) + ((q11EdgeS002G027082P03LogK : Rat) * L2.hi)) = N3.frac (16451583245630167533115027674522263190099080527785105071728393595507064252728942195344298738986760647059016260438636760682341444835835011695762362878703727114975006425268363) (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260615984586 : Int) * 14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 ≤ (16451583245555755973304208277957139767801795745701081079783572612357070123090181537366984572035128741877594586392752278550899052850903869162049375470936940442140821930458997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7535504841230494925231651123634773285204856386270664720238264973050532920079082027286439378252021634779489248123819277444104163759548863774137776139932266977530466294300672 rfl
  have hInt115 : (16451583245555755973304208277957139767801795745701081079783572612357070123090181537366984572035128741877594586392752278550899052850903869162049375470936940442140821930458997 : Int) * 1099511627776 < ((1260615984586 : Int)+1) * 14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6813596943121677161380842524746124665540193139667968415298339461002657983974092172905580567244094654823721744388742253726951582210328665014322879467875733022469533705699327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogK : Rat) * L2.lo))) = N3.frac (1260615984586) 1099511627776 := root129_rdn_cert (1260615984586 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260615984593 : Int)-1) * 14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 < (16451583245630167533115027674522263190099080527785105071728393595507064252728942195344298738986760647059016260438636760682341444835835011695762362878703727114975006425268363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3257269388062679739229606473780829714973220218126497063189351812689485411665536211668539630876357321197561955049460492540465878458519432948824122129941620202876699764850687 rfl
  have hInt119 : (16451583245630167533115027674522263190099080527785105071728393595507064252728942195344298738986760647059016260438636760682341444835835011695762362878703727114975006425268363 : Int) * 1099511627776 ≤ (1260615984593 : Int) * 14349101784352172086612493648380897950745049525938633135536604434053190904053174200192019945496116289603210992512561531171055745969877528788460655607808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11091832396289492347382887174600068235771829307812136072347252621363705492387637988523480314619758968405649037463101038630589867511358095839636533477866379797123300235149312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogUp - q11EdgeS002G027082P03LogDown) / q11EdgeS002G027082P03LogDown)) + ((q11EdgeS002G027082P03LogK : Rat) * L2.hi))) = N3.frac (1260615984593) 1099511627776 := root129_rup_cert (1260615984593 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082P03LogPositive.lo = N3.frac (630307992293) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G027082P03LogPositive.hi = N3.frac (1260615984593) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260615984586 : Int) * 549755813888 = (630307992293 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogK : Rat) * L2.lo))) = q11EdgeS002G027082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260615984593 : Int) * 1099511627776 = (1260615984593 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082P03LogY * q11EdgeS002G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P03LogY) * q11EdgeS002G027082P03LogP6) / ((1 : Rat) - (q11EdgeS002G027082P03LogY ^ 2))))) + ((q11EdgeS002G027082P03LogUp - q11EdgeS002G027082P03LogDown) / q11EdgeS002G027082P03LogDown)) + ((q11EdgeS002G027082P03LogK : Rat) * L2.hi))) = q11EdgeS002G027082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082P03LogValue : QI := ⟨((630307992293 : Rat) / 549755813888), ((1260615984593 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P03LogValue_exact : logI q11EdgeS002G027082P03LogArgument = q11EdgeS002G027082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P03LogArgument q11EdgeS002G027082P03LogK q11EdgeS002G027082P03LogPositive q11EdgeS002G027082P03LogValue q11EdgeS002G027082P03LogK_exact q11EdgeS002G027082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03LogArgument = N3.frac (4984946065613356385326037404187880168421281) (1583914041303895611811061398895761126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1583914041303895611811061398895761126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583914041303895611811061398895761126562499 rfl
  have hInt7 : (0 : Int) * 1583914041303895611811061398895761126562500 < (4984946065613356385326037404187880168421281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4984946065613356385326037404187880168421280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P03LogPositive.lo = N3.frac (630307992293) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G027082P03LogPositive.hi = N3.frac (1260615984593) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082P03LogValue.lo = N3.frac (630307992293) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G027082P03LogValue.hi = N3.frac (1260615984593) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (630307992293 : Int) * 549755813888 = (630307992293 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G027082P03LogPositive.lo = q11EdgeS002G027082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260615984593 : Int) * 1099511627776 = (1260615984593 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082P03LogPositive.hi = q11EdgeS002G027082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P03AtanMagnitude : Rat := ((740044176666954132197 : Rat) / 78851206462500000000)
def q11EdgeS002G027082P03AtanReduced : Rat := ((78851206462500000000 : Rat) / 740044176666954132197)
def q11EdgeS002G027082P03AtanRatio : Rat := ((78851206462500000000 : Rat) / 740044176666954132197)
def q11EdgeS002G027082P03AtanDown : Rat := ((29288055059 : Rat) / 274877906944)
def q11EdgeS002G027082P03AtanUp : Rat := ((117152220237 : Rat) / 1099511627776)
def q11EdgeS002G027082P03AtanIndex : Nat := 0
theorem q11EdgeS002G027082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P03AtanArgument = q11EdgeS002G027082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P03AtanArgument = N3.frac (740044176666954132197) (78851206462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (78851206462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78851206462499999999 rfl
  have hInt5 : (0 : Int) * 78851206462500000000 ≤ (740044176666954132197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740044176666954132197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P03AtanMagnitude = N3.frac (740044176666954132197) (78851206462500000000) := rfl
  have hInt8 : (78851206462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78851206462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740044176666954132197 : Int) * 78851206462500000000 = (740044176666954132197 : Int) * 78851206462500000000 := rfl
  have hBridge11 : q11EdgeS002G027082P03AtanArgument = q11EdgeS002G027082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P03AtanMagnitude = q11EdgeS002G027082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P03AtanMagnitude = N3.frac (740044176666954132197) (78851206462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (78851206462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78851206462499999999 rfl
  have hInt5 : (1 : Int) * 78851206462500000000 < (740044176666954132197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661192970204454132196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (78851206462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 78851206462500000000 * (740044176666954132197 : Int) = (78851206462500000000 : Int) * 1 * (740044176666954132197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P03AtanMagnitude) = N3.frac (78851206462500000000) (740044176666954132197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P03AtanReduced = N3.frac (78851206462500000000) (740044176666954132197) := rfl
  have hInt14 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (78851206462500000000 : Int) * 740044176666954132197 = (78851206462500000000 : Int) * 740044176666954132197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P03AtanMagnitude) = q11EdgeS002G027082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P03AtanIndex_exact : atIdx q11EdgeS002G027082P03AtanReduced = q11EdgeS002G027082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P03AtanReduced = N3.frac (78851206462500000000) (740044176666954132197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (740044176666954132197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740044176666954132196 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (78851206462500000000 : Int) * 8 < (1 : Int) * 740044176666954132197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109234524966954132196 rfl
  have hBridge13 : q11EdgeS002G027082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082P03AtanIndex]
theorem q11EdgeS002G027082P03AtanRatio_exact : (q11EdgeS002G027082P03AtanReduced - (q11EdgeS002G027082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P03AtanReduced * ((q11EdgeS002G027082P03AtanIndex : Rat) / 4)) = q11EdgeS002G027082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P03AtanReduced = N3.frac (78851206462500000000) (740044176666954132197) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((78851206462500000000 : Int) * 1 - (0 : Int) * 740044176666954132197) * (740044176666954132197 : Int) = (78851206462500000000 : Int) * 740044176666954132197 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082P03AtanReduced - ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (78851206462500000000) (740044176666954132197) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78851206462500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 740044176666954132197 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082P03AtanReduced * ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P03AtanReduced * ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (78851206462500000000 : Int) * 1 * (740044176666954132197 : Int) = (78851206462500000000 : Int) * 740044176666954132197 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P03AtanReduced - ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P03AtanReduced * ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (78851206462500000000) (740044176666954132197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P03AtanRatio = N3.frac (78851206462500000000) (740044176666954132197) := rfl
  have hInt35 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (740044176666954132197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (78851206462500000000 : Int) * 740044176666954132197 = (78851206462500000000 : Int) * 740044176666954132197 := rfl
  have hBridge38 : ((q11EdgeS002G027082P03AtanReduced - ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P03AtanReduced * ((q11EdgeS002G027082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P03AtanDown_exact : rdn q11EdgeS002G027082P03AtanRatio = q11EdgeS002G027082P03AtanDown := by
  have hBridge1 : q11EdgeS002G027082P03AtanRatio = N3.frac (78851206462500000000) (740044176666954132197) := rfl
  have hInt2 : 0 < (740044176666954132197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117152220236 : Int) * 740044176666954132197 ≤ (78851206462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428522783946797461508 rfl
  have hInt4 : (78851206462500000000 : Int) * 1099511627776 < ((117152220236 : Int)+1) * 740044176666954132197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311521392720156670688 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P03AtanRatio) = N3.frac (117152220236) 1099511627776 := root129_rdn_cert (117152220236 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117152220236 : Int) * 274877906944 = (29288055059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P03AtanRatio) = q11EdgeS002G027082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P03AtanUp_exact : rup q11EdgeS002G027082P03AtanRatio = q11EdgeS002G027082P03AtanUp := by
  have hBridge1 : q11EdgeS002G027082P03AtanRatio = N3.frac (78851206462500000000) (740044176666954132197) := rfl
  have hInt2 : 0 < (740044176666954132197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117152220237 : Int)-1) * 740044176666954132197 < (78851206462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428522783946797461507 rfl
  have hInt4 : (78851206462500000000 : Int) * 1099511627776 ≤ (117152220237 : Int) * 740044176666954132197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311521392720156670689 rfl
  have hBridge5 : (rup q11EdgeS002G027082P03AtanRatio) = N3.frac (117152220237) 1099511627776 := root129_rup_cert (117152220237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P03AtanUp = N3.frac (117152220237) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117152220237 : Int) * 1099511627776 = (117152220237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P03AtanRatio) = q11EdgeS002G027082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P03AtanH0 : Rat := ((8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G027082P03AtanH1 : Rat := ((37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G027082P03AtanH2 : Rat := ((296529021703516501424373098911711654330789216974833180369429464374571933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G027082P03AtanH3 : Rat := ((560245856923636145692441335622346787442261760815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G027082P03AtanH4 : Rat := ((823416389462806418169167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G027082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P03AtanP1 : Rat := ((857790169139015493481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G027082P03AtanP2 : Rat := ((735803974271540808312696084005765953497361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G027082P03AtanP3 : Rat := ((631165415543544794441583451706763247300585218518833137246203641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G027082P03AtanP4 : Rat := ((541407488553794287793042437110473213711016812920896701773711024288381729547433964321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G027082P03AtanP5 : Rat := ((464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G027082P03AtanP6 : Rat := ((398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G027082P03AtanH6_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 6 0 = q11EdgeS002G027082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P03AtanH5_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 5 1 = q11EdgeS002G027082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-857790169139015493481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH6)) = q11EdgeS002G027082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P03AtanDown ^ 2) 5 0 q11EdgeS002G027082P03AtanH6 q11EdgeS002G027082P03AtanH5 q11EdgeS002G027082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_264be756014ba9c7 : q11EdgeS002G027082P03AtanH4 = N3.frac (823416389462806418169167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanH4_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 4 2 = q11EdgeS002G027082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH4 = N3.frac (823416389462806418169167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_264be756014ba9c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-857790169139015493481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-857790169139015493481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH5) = N3.frac (-857790169139015493481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-857790169139015493481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823416389462806418169167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH5)) = N3.frac (823416389462806418169167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823416389462806418169167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823416389462806418169167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH5)) = q11EdgeS002G027082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P03AtanDown ^ 2) 4 1 q11EdgeS002G027082P03AtanH5 q11EdgeS002G027082P03AtanH4 q11EdgeS002G027082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_688727e0668a709c : q11EdgeS002G027082P03AtanH3 = N3.frac (560245856923636145692441335622346787442261760815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanH3_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 3 3 = q11EdgeS002G027082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH3 = N3.frac (560245856923636145692441335622346787442261760815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_688727e0668a709c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P03AtanH4 = N3.frac (823416389462806418169167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_264be756014ba9c7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-857790169139015493481 : Int) * (823416389462806418169167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-706318483989138172377129754236183795043700327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH4) = N3.frac (-706318483989138172377129754236183795043700327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-706318483989138172377129754236183795043700327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560245856923636145692441335622346787442261760815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH4)) = N3.frac (560245856923636145692441335622346787442261760815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560245856923636145692441335622346787442261760815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560245856923636145692441335622346787442261760815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH4)) = q11EdgeS002G027082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P03AtanDown ^ 2) 3 2 q11EdgeS002G027082P03AtanH4 q11EdgeS002G027082P03AtanH3 q11EdgeS002G027082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_670e707226adaf76 : q11EdgeS002G027082P03AtanH2 = N3.frac (296529021703516501424373098911711654330789216974833180369429464374571933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanH2_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 2 4 = q11EdgeS002G027082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH2 = N3.frac (296529021703516501424373098911711654330789216974833180369429464374571933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_670e707226adaf76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P03AtanH3 = N3.frac (560245856923636145692441335622346787442261760815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_688727e0668a709c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-857790169139015493481 : Int) * (560245856923636145692441335622346787442261760815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-480573388369958523778952874632402115699888076459337460209473213747015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH3) = N3.frac (-480573388369958523778952874632402115699888076459337460209473213747015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-480573388369958523778952874632402115699888076459337460209473213747015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296529021703516501424373098911711654330789216974833180369429464374571933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH3)) = N3.frac (296529021703516501424373098911711654330789216974833180369429464374571933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296529021703516501424373098911711654330789216974833180369429464374571933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296529021703516501424373098911711654330789216974833180369429464374571933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH3)) = q11EdgeS002G027082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P03AtanDown ^ 2) 2 3 q11EdgeS002G027082P03AtanH3 q11EdgeS002G027082P03AtanH2 q11EdgeS002G027082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59991d1f77562d5a : q11EdgeS002G027082P03AtanH1 = N3.frac (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanH1_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 1 5 = q11EdgeS002G027082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH1 = N3.frac (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_59991d1f77562d5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P03AtanH2 = N3.frac (296529021703516501424373098911711654330789216974833180369429464374571933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_670e707226adaf76
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-857790169139015493481 : Int) * (296529021703516501424373098911711654330789216974833180369429464374571933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-254359679681686215934654246953066721793950084009393376345850399206152456587179303294127068773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH2) = N3.frac (-254359679681686215934654246953066721793950084009393376345850399206152456587179303294127068773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-254359679681686215934654246953066721793950084009393376345850399206152456587179303294127068773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH2)) = N3.frac (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH2)) = q11EdgeS002G027082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P03AtanDown ^ 2) 1 4 q11EdgeS002G027082P03AtanH2 q11EdgeS002G027082P03AtanH1 q11EdgeS002G027082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35cff09a9bb24ad6 : q11EdgeS002G027082P03AtanH0 = N3.frac (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanH0_exact : hsum (-q11EdgeS002G027082P03AtanDown ^ 2) 0 6 = q11EdgeS002G027082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge8 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (-857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P03AtanH0 = N3.frac (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_35cff09a9bb24ad6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P03AtanH1 = N3.frac (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_59991d1f77562d5a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-857790169139015493481 : Int) * (37390065162979616658306222074852241694437185830937108535410025104862813963039283026975056439707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-32072830320271096276802067589437682672448480093115216759805331098719797713798129197225968446784170746126695528050067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH1) = N3.frac (-32072830320271096276802067589437682672448480093115216759805331098719797713798129197225968446784170746126695528050067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-32072830320271096276802067589437682672448480093115216759805331098719797713798129197225968446784170746126695528050067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH1)) = N3.frac (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P03AtanDown ^ 2)) * q11EdgeS002G027082P03AtanH1)) = q11EdgeS002G027082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P03AtanDown ^ 2) 0 5 q11EdgeS002G027082P03AtanH1 q11EdgeS002G027082P03AtanH0 q11EdgeS002G027082P03AtanH1_exact hBridge33
theorem q11EdgeS002G027082P03AtanP0_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9f28d71c931b95a : q11EdgeS002G027082P03AtanP1 = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanP1_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP1 = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c9f28d71c931b95a
  have hBridge2 : q11EdgeS002G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge10 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (857790169139015493481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03AtanP0 * (q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (857790169139015493481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (857790169139015493481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P03AtanP0 * (q11EdgeS002G027082P03AtanDown ^ 2)) = q11EdgeS002G027082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03AtanDown ^ 2) 0 q11EdgeS002G027082P03AtanP0 q11EdgeS002G027082P03AtanP1 q11EdgeS002G027082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63c269f637ee0914 : q11EdgeS002G027082P03AtanP2 = N3.frac (735803974271540808312696084005765953497361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanP2_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP2 = N3.frac (735803974271540808312696084005765953497361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63c269f637ee0914
  have hBridge2 : q11EdgeS002G027082P03AtanP1 = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c9f28d71c931b95a
  have hBridge3 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge10 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (857790169139015493481 : Int) * (857790169139015493481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (735803974271540808312696084005765953497361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03AtanP1 * (q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (735803974271540808312696084005765953497361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (735803974271540808312696084005765953497361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (735803974271540808312696084005765953497361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P03AtanP1 * (q11EdgeS002G027082P03AtanDown ^ 2)) = q11EdgeS002G027082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03AtanDown ^ 2) 1 q11EdgeS002G027082P03AtanP1 q11EdgeS002G027082P03AtanP2 q11EdgeS002G027082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3fde0af2e41c45ad : q11EdgeS002G027082P03AtanP3 = N3.frac (631165415543544794441583451706763247300585218518833137246203641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanP3_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP3 = N3.frac (631165415543544794441583451706763247300585218518833137246203641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3fde0af2e41c45ad
  have hBridge2 : q11EdgeS002G027082P03AtanP2 = N3.frac (735803974271540808312696084005765953497361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63c269f637ee0914
  have hBridge3 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge10 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (735803974271540808312696084005765953497361 : Int) * (857790169139015493481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (631165415543544794441583451706763247300585218518833137246203641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03AtanP2 * (q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (631165415543544794441583451706763247300585218518833137246203641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (631165415543544794441583451706763247300585218518833137246203641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (631165415543544794441583451706763247300585218518833137246203641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P03AtanP2 * (q11EdgeS002G027082P03AtanDown ^ 2)) = q11EdgeS002G027082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03AtanDown ^ 2) 2 q11EdgeS002G027082P03AtanP2 q11EdgeS002G027082P03AtanP3 q11EdgeS002G027082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48bd45c8bd268303 : q11EdgeS002G027082P03AtanP4 = N3.frac (541407488553794287793042437110473213711016812920896701773711024288381729547433964321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanP4_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP4 = N3.frac (541407488553794287793042437110473213711016812920896701773711024288381729547433964321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48bd45c8bd268303
  have hBridge2 : q11EdgeS002G027082P03AtanP3 = N3.frac (631165415543544794441583451706763247300585218518833137246203641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3fde0af2e41c45ad
  have hBridge3 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge10 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (631165415543544794441583451706763247300585218518833137246203641 : Int) * (857790169139015493481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (541407488553794287793042437110473213711016812920896701773711024288381729547433964321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03AtanP3 * (q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (541407488553794287793042437110473213711016812920896701773711024288381729547433964321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (541407488553794287793042437110473213711016812920896701773711024288381729547433964321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (541407488553794287793042437110473213711016812920896701773711024288381729547433964321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P03AtanP3 * (q11EdgeS002G027082P03AtanDown ^ 2)) = q11EdgeS002G027082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03AtanDown ^ 2) 3 q11EdgeS002G027082P03AtanP3 q11EdgeS002G027082P03AtanP4 q11EdgeS002G027082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_db6a7d8461db586c : q11EdgeS002G027082P03AtanP5 = N3.frac (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanP5_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP5 = N3.frac (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_db6a7d8461db586c
  have hBridge2 : q11EdgeS002G027082P03AtanP4 = N3.frac (541407488553794287793042437110473213711016812920896701773711024288381729547433964321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48bd45c8bd268303
  have hBridge3 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge10 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (541407488553794287793042437110473213711016812920896701773711024288381729547433964321 : Int) * (857790169139015493481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03AtanP4 * (q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P03AtanP4 * (q11EdgeS002G027082P03AtanDown ^ 2)) = q11EdgeS002G027082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03AtanDown ^ 2) 4 q11EdgeS002G027082P03AtanP4 q11EdgeS002G027082P03AtanP5 q11EdgeS002G027082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b26fbc5137d8c115 : q11EdgeS002G027082P03AtanP6 = N3.frac (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanP6_exact : (q11EdgeS002G027082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P03AtanP6 = N3.frac (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b26fbc5137d8c115
  have hBridge2 : q11EdgeS002G027082P03AtanP5 = N3.frac (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_db6a7d8461db586c
  have hBridge3 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29288055059 : Int) * (29288055059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (857790169139015493481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P03AtanDown ^ 2) = (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanDown) := pow_two q11EdgeS002G027082P03AtanDown
  have hBridge10 : (q11EdgeS002G027082P03AtanDown ^ 2) = N3.frac (857790169139015493481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464414021179688796912843081085673418452433570634726343020500491295591794559145036759191371596343962091401 : Int) * (857790169139015493481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P03AtanP5 * (q11EdgeS002G027082P03AtanDown ^ 2)) = N3.frac (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P03AtanP5 * (q11EdgeS002G027082P03AtanDown ^ 2)) = q11EdgeS002G027082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P03AtanDown ^ 2) 5 q11EdgeS002G027082P03AtanP5 q11EdgeS002G027082P03AtanP6 q11EdgeS002G027082P03AtanP5_exact hBridge19
def q11EdgeS002G027082P03AtanSeries : QI := ⟨((244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Rat) / (45045 * 2 ^ 494)), ((244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G027082P03AtanShifted : QI := ⟨((244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Rat) / (45045 * 2 ^ 494)), ((244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G027082P03AtanPositive : QI := ⟨((64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313 : Rat) / (859165191650390625 * 2 ^ 494)), ((64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G027082P03AtanValue : QI := ⟨((402599235999 : Rat) / 274877906944), ((805198471999 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5f3b117ef766225f : q11EdgeS002G027082P03AtanSeries.lo = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a06e114eb5d224e8 : q11EdgeS002G027082P03AtanSeries.hi = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanSeries_exact : atser q11EdgeS002G027082P03AtanRatio = q11EdgeS002G027082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P03AtanRatio q11EdgeS002G027082P03AtanDown q11EdgeS002G027082P03AtanUp q11EdgeS002G027082P03AtanH0 q11EdgeS002G027082P03AtanP6 q11EdgeS002G027082P03AtanSeries
    q11EdgeS002G027082P03AtanDown_exact q11EdgeS002G027082P03AtanUp_exact q11EdgeS002G027082P03AtanH0_exact q11EdgeS002G027082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03AtanDown = N3.frac (29288055059) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G027082P03AtanUp = N3.frac (117152220237) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P03AtanH0 = N3.frac (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_35cff09a9bb24ad6
  have hBridge7 : q11EdgeS002G027082P03AtanP6 = N3.frac (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b26fbc5137d8c115
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (29288055059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29288055059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29288055059 : Int) * (8500924136586408308132377554097913681990132555667058077267746959258244323426066543837176067376730372716058678622769773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (248975534164724762839636111264995446995156418985085179439568449227635289544176840451701049792406772851505517952978467402704931607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanH0) = N3.frac (248975534164724762839636111264995446995156418985085179439568449227635289544176840451701049792406772851505517952978467402704931607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29288055059 : Int) * (398369781778255576805064368671806575356962098521404611195464439863414070306961939937751897071500560509495459862319866841656881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) = N3.frac (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) / (13 : Rat)) = N3.frac (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((248975534164724762839636111264995446995156418985085179439568449227635289544176840451701049792406772851505517952978467402704931607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanH0) - ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) / (13 : Rat))) = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((248975534164724762839636111264995446995156418985085179439568449227635289544176840451701049792406772851505517952978467402704931607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11667476102563364262440528539698945680052938520471080742709250325796265730865598327914328594111809275951464120758148819527995165514210979 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (244556773259605421232530723914311116414141671898549370740019085404233742866536257388825075594555182586708365310971574728065760681250772660487443316452411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanH0) + ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) / (13 : Rat))) = N3.frac (244556773259605421232530723914311116414141671898549370740019085404233742866536257388825075594555182586708365310971574728065760681250772660487443316452411) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117152220237 : Int) * 274877906944 - (29288055059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G027082P03AtanUp - q11EdgeS002G027082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((244556773259605421232530723914311116414141671898549370740019085404233742866536257388825075594555182586708365310971574728065760681250772660487443316452411 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanH0) + ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P03AtanUp - q11EdgeS002G027082P03AtanDown)) = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082P03AtanSeries.lo = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f3b117ef766225f
  have hBridge52 : q11EdgeS002G027082P03AtanSeries.hi = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a06e114eb5d224e8
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanH0) - ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) / (13 : Rat))) = q11EdgeS002G027082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanH0) + ((q11EdgeS002G027082P03AtanDown * q11EdgeS002G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P03AtanUp - q11EdgeS002G027082P03AtanDown)) = q11EdgeS002G027082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_afba655ba6b1035f : q11EdgeS002G027082P03AtanShifted.lo = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14c5d92f749ab858 : q11EdgeS002G027082P03AtanShifted.hi = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanShifted_exact : atanS q11EdgeS002G027082P03AtanReduced = q11EdgeS002G027082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P03AtanReduced q11EdgeS002G027082P03AtanRatio q11EdgeS002G027082P03AtanIndex q11EdgeS002G027082P03AtanSeries q11EdgeS002G027082P03AtanShifted
    q11EdgeS002G027082P03AtanIndex_exact q11EdgeS002G027082P03AtanRatio_exact q11EdgeS002G027082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03AtanSeries.lo = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f3b117ef766225f
  have hBridge5 : q11EdgeS002G027082P03AtanSeries.hi = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a06e114eb5d224e8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082P03AtanSeries.lo) = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082P03AtanSeries.hi) = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082P03AtanShifted.lo = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afba655ba6b1035f
  have hBridge17 : q11EdgeS002G027082P03AtanShifted.hi = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14c5d92f749ab858
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082P03AtanSeries.lo) = q11EdgeS002G027082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082P03AtanSeries.hi) = q11EdgeS002G027082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6350373cb423d918 : q11EdgeS002G027082P03AtanPositive.lo = N3.frac (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd7529af4e9e649b : q11EdgeS002G027082P03AtanPositive.hi = N3.frac (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P03AtanPositive_exact : atanP q11EdgeS002G027082P03AtanMagnitude = q11EdgeS002G027082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P03AtanMagnitude q11EdgeS002G027082P03AtanReduced q11EdgeS002G027082P03AtanShifted q11EdgeS002G027082P03AtanPositive
    q11EdgeS002G027082P03AtanReduced_exact q11EdgeS002G027082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03AtanMagnitude = N3.frac (740044176666954132197) (78851206462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (78851206462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78851206462499999999 rfl
  have hInt7 : (1 : Int) * 78851206462500000000 < (740044176666954132197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661192970204454132196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P03AtanShifted.lo = N3.frac (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afba655ba6b1035f
  have hBridge24 : q11EdgeS002G027082P03AtanShifted.hi = N3.frac (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14c5d92f749ab858
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (244556773261700810054028043106937951033425842410546796345917340893858045331950138779741428199753792242990060018855385786354033320291800892830543935941691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P03AtanShifted.hi) = N3.frac (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (244556773259524565623139959799972403551361558204986603876072220814686767761778489267310176998142736289551170472689231081708906709931443653990429834367941 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P03AtanShifted.lo) = N3.frac (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P03AtanPositive.lo = N3.frac (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6350373cb423d918
  have hBridge46 : q11EdgeS002G027082P03AtanPositive.hi = N3.frac (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd7529af4e9e649b
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P03AtanShifted.hi) = q11EdgeS002G027082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P03AtanShifted.lo) = q11EdgeS002G027082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P03AtanValue_exact : atanI q11EdgeS002G027082P03AtanArgument = q11EdgeS002G027082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P03AtanArgument q11EdgeS002G027082P03AtanMagnitude q11EdgeS002G027082P03AtanPositive q11EdgeS002G027082P03AtanValue
    q11EdgeS002G027082P03AtanMagnitude_exact q11EdgeS002G027082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03AtanArgument = N3.frac (740044176666954132197) (78851206462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (78851206462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78851206462499999999 rfl
  have hInt7 : (0 : Int) * 78851206462500000000 ≤ (740044176666954132197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740044176666954132197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P03AtanPositive.lo = N3.frac (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6350373cb423d918
  have hBridge10 : q11EdgeS002G027082P03AtanPositive.hi = N3.frac (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd7529af4e9e649b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1610396943996 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1867692982891257085951711502457848901820278645798127231152847813899451697498067288016485558369649353121343689938250884013198333359583990466772151451384978296052645888 rfl
  have hInt13 : (64361720173316036896786657428684817464099846549345335546952221825575607013881864441687645933692047241722167855135138706498036987214876919069851311411226158569708227313 : Int) * 1099511627776 < ((1610396943996 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42075795594916202308605803252552518673943972396809255734613003825577070169732039698958260820535036847158157595175424531088506061788397513165053154148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P03AtanPositive.lo) = N3.frac (1610396943996) 1099511627776 := root129_rdn_cert (1610396943996 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1610396943998 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3563358253923737806794029618633041246318650713320290263562771042652211106188937794517200756143875152427545076502935101420038643974769630776529743146226466087675887615 rfl
  have hInt17 : (64361720173357545465405576899981248168552192766567504093011377554954966209025552127169865335051113730358802633366144275268086963473063193919867624936148004259254072591 : Int) * 1099511627776 ≤ (1610396943998 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40380130323883721587763485136377326329445600329287092702203080596824310761041169192457545622760811047851956208610740313681665751173211872855295562453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G027082P03AtanPositive.hi) = N3.frac (1610396943998) 1099511627776 := root129_rup_cert (1610396943998 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P03AtanValue.lo = N3.frac (402599235999) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G027082P03AtanValue.hi = N3.frac (805198471999) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610396943996 : Int) * 274877906944 = (402599235999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P03AtanPositive.lo) = q11EdgeS002G027082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610396943998 : Int) * 549755813888 = (805198471999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P03AtanPositive.hi) = q11EdgeS002G027082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P03 : EV := ⟨⟨((-525013811975 : Rat) / 1099511627776), ((-2050835203 : Rat) / 4294967296)⟩, ⟨((630307992293 : Rat) / 1099511627776), ((1260615984593 : Rat) / 2199023255552)⟩, ⟨((402599235999 : Rat) / 274877906944), ((805198471999 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G027082P03AtU_exact : edge q11EdgeS002G027082P03U q11EdgeS002G027082Y = q11EdgeS002G027082P03 := by
  refine q11Edge082_exact q11EdgeS002G027082P03U q11EdgeS002G027082Y q11EdgeS002G027082P03LogArgument q11EdgeS002G027082P03AtanArgument q11EdgeS002G027082P03LogValue q11EdgeS002G027082P03AtanValue q11EdgeS002G027082P03
    q11EdgeS002G027082P03LogArgument_exact q11EdgeS002G027082P03AtanArgument_exact q11EdgeS002G027082P03LogValue_exact q11EdgeS002G027082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P03U = N3.frac (2220132530000862396591) (1258536468007143451250) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (1258536468007143451250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258536468007143451249 rfl
  have hInt18 : (0 : Int) * 1258536468007143451250 ≤ (2220132530000862396591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220132530000862396591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P03LogValue.lo = N3.frac (630307992293) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G027082P03LogValue.hi = N3.frac (1260615984593) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (630307992293 : Int) * (1099511627776 : Int) = (630307992293 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) = N3.frac (630307992293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1260615984593 : Int) * (2199023255552 : Int) = (1260615984593 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) = N3.frac (1260615984593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P03AtanValue.lo = N3.frac (402599235999) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G027082P03AtanValue.hi = N3.frac (805198471999) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((630307992293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-469203635483 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) - (1 : Rat)) = N3.frac (-469203635483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2220132530000862396591 : Int) * (-469203635483 : Int) * (1383775480553992042879826001920000 : Int) = (-1041694254330475201605725345838453 : Int) * 1258536468007143451250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1041694254330475201605725345838453) (1383775480553992042879826001920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162149188365612566999728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (402599235999 : Int) * (2162149188365612566999728128 : Int) = (595226915238785839566328125 : Int) * 1006829174405714761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.lo) = N3.frac (595226915238785839566328125) (2162149188365612566999728128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162149188365612566999728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1041694254330475201605725345838453 : Int) * 2162149188365612566999728128 + (595226915238785839566328125 : Int) * 1383775480553992042879826001920000) * (1383775480553992042879826001920000 : Int) = (-660749028577652264283275345838453 : Int) * 1383775480553992042879826001920000 * 2162149188365612566999728128 := rfl
  have hBridge57 : ((q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.lo)) = N3.frac (-660749028577652264283275345838453) (1383775480553992042879826001920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1260615984593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938407270959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) - (1 : Rat)) = N3.frac (-938407270959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1258536468007143451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2220132530000862396591 : Int) * (-938407270959 : Int) * (2767550961107984085759652003840000 : Int) = (-2083388508645409475501444654900769 : Int) * 1258536468007143451250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2083388508645409475501444654900769) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (805198471999 : Int) * (4324298376731225133999456256 : Int) = (1190453830479050139253828125 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.hi) = N3.frac (1190453830479050139253828125) (4324298376731225133999456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2083388508645409475501444654900769 : Int) * 4324298376731225133999456256 + (1190453830479050139253828125 : Int) * 2767550961107984085759652003840000) * (2767550961107984085759652003840000 : Int) = (-1321498057138817386378994654900769 : Int) * 2767550961107984085759652003840000 * 4324298376731225133999456256 := rfl
  have hBridge77 : ((q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.hi)) = N3.frac (-1321498057138817386378994654900769) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383775480553992042879826001920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-525013811975 : Int) * 1383775480553992042879826001920000 ≤ (-660749028577652264283275345838453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363664117558884617096063428329472 rfl
  have hInt80 : (-660749028577652264283275345838453 : Int) * 1099511627776 < ((-525013811975 : Int)+1) * 1383775480553992042879826001920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020111362995107425783762573590527 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.lo))) = N3.frac (-525013811975) 1099511627776 := root129_rdn_cert (-525013811975 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2767550961107984085759652003840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-525013811968 : Int)-1) * 2767550961107984085759652003840000 < (-1321498057138817386378994654900769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249827012483964206579927016800255 rfl
  have hInt84 : (-1321498057138817386378994654900769 : Int) * 1099511627776 ≤ (-525013811968 : Int) * 2767550961107984085759652003840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517723948624019879179724987039744 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.hi))) = N3.frac (-525013811968) 1099511627776 := root129_rup_cert (-525013811968 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P03.g.lo = N3.frac (-525013811975) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-525013811975 : Int) * 1099511627776 = (-525013811975 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.lo))) = q11EdgeS002G027082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P03.g.hi = N3.frac (-2050835203) (4294967296) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-525013811968 : Int) * 4294967296 = (-2050835203 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P03AtanValue.hi))) = q11EdgeS002G027082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P03.l.lo = N3.frac (630307992293) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (630307992293 : Int) * 1099511627776 = (630307992293 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.lo) = q11EdgeS002G027082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P03.l.hi = N3.frac (1260615984593) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1260615984593 : Int) * 2199023255552 = (1260615984593 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P03LogValue.hi) = q11EdgeS002G027082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P03.a.lo = N3.frac (402599235999) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (402599235999 : Int) * 274877906944 = (402599235999 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G027082P03AtanValue.lo = q11EdgeS002G027082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P03.a.hi = N3.frac (805198471999) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805198471999 : Int) * 549755813888 = (805198471999 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G027082P03AtanValue.hi = q11EdgeS002G027082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P03_exact : edge (q11EdgeS002G027082X - pinnedEdge 3) q11EdgeS002G027082Y = q11EdgeS002G027082P03 := by
  rw [q11EdgeS002G027082P03U_exact]
  exact q11EdgeS002G027082P03AtU_exact

end Li2Lean.P0.Q11Data
end
