/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G000.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G000082F01U : Rat := ((1419297879068514483461 : Rat) / 459594294761086445000)
def q11EdgeS005G000082F01LogArgument : Rat := ((2255461841764825258813806242881927642538521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082F01AtanArgument : Rat := ((1419297879068514483461 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082F01U_exact : q11EdgeS005G000082X + frequencyEdge 1 = q11EdgeS005G000082F01U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 2 + (3 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (1419297879068514483461 : Int) * 459594294761086445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X + frequencyEdge 1) = N3.frac (1419297879068514483461) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082F01U = N3.frac (1419297879068514483461) (459594294761086445000) := by simp only [q11EdgeS005G000082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1419297879068514483461 : Int) * 459594294761086445000 = (1419297879068514483461 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X + frequencyEdge 1) = q11EdgeS005G000082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082F01LogArgument_exact : q11EdgeS005G000082F01U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082F01LogArgument := by
  have hBridge1 : q11EdgeS005G000082F01U = N3.frac (1419297879068514483461) (459594294761086445000) := by simp only [q11EdgeS005G000082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1419297879068514483461 : Int) * (1419297879068514483461 : Int) * (211226915776940411304742236762738025000000 : Int) = (2014406469528383563118649992881927642538521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01U * q11EdgeS005G000082F01U) = N3.frac (2014406469528383563118649992881927642538521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01U ^ 2) = (q11EdgeS005G000082F01U * q11EdgeS005G000082F01U) := pow_two q11EdgeS005G000082F01U
  have hBridge8 : (q11EdgeS005G000082F01U ^ 2) = N3.frac (2014406469528383563118649992881927642538521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98194780357500000 : Int) * (98194780357500000 : Int) * (8449076631077616452189689470509521 : Int) = (9642214889457667827806250000000000 : Int) * 91918858952217289 * 91918858952217289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G000082Y * q11EdgeS005G000082Y) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G000082Y ^ 2) = (q11EdgeS005G000082Y * q11EdgeS005G000082Y) := pow_two q11EdgeS005G000082Y
  have hBridge16 : (q11EdgeS005G000082Y ^ 2) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := hBridge15.trans hBridge14
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2014406469528383563118649992881927642538521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (2255461841764825258813806242881927642538521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082F01U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (2255461841764825258813806242881927642538521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082F01LogArgument = N3.frac (2255461841764825258813806242881927642538521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2255461841764825258813806242881927642538521 : Int) * 211226915776940411304742236762738025000000 = (2255461841764825258813806242881927642538521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082F01U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082F01AtanArgument_exact : q11EdgeS005G000082F01U / q11EdgeS005G000082Y = q11EdgeS005G000082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G000082F01U = N3.frac (1419297879068514483461) (459594294761086445000) := by simp only [q11EdgeS005G000082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1419297879068514483461 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (1419297879068514483461 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01U / q11EdgeS005G000082Y) = N3.frac (1419297879068514483461) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082F01AtanArgument = N3.frac (1419297879068514483461) (490973901787500000000) := by simp only [q11EdgeS005G000082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1419297879068514483461 : Int) * 490973901787500000000 = (1419297879068514483461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F01U / q11EdgeS005G000082Y) = q11EdgeS005G000082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082F01LogK : Int := 4
def q11EdgeS005G000082F01LogDown : Rat := ((91722542197 : Rat) / 137438953472)
def q11EdgeS005G000082F01LogUp : Rat := ((733780337577 : Rat) / 1099511627776)
def q11EdgeS005G000082F01LogY : Rat := ((-45716411275 : Rat) / 229161495669)
theorem q11EdgeS005G000082F01LogK_exact : logRed q11EdgeS005G000082F01LogArgument = q11EdgeS005G000082F01LogK := by
  have hBridge1 : q11EdgeS005G000082F01LogArgument = N3.frac (2255461841764825258813806242881927642538521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (74879055721846997223226167553140973003881 : Int) * 2255461841764825258813806242881927642538521 + (-799551763120736435274632626141189394941265 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082F01LogArgument.num = (2255461841764825258813806242881927642538521 : Int) ∧ q11EdgeS005G000082F01LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (74879055721846997223226167553140973003881) (-799551763120736435274632626141189394941265) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2255461841764825258813806242881927642538521 := by decide +kernel
  have hInt6 : (2255461841764825258813806242881927642538521 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2255461841764825258813806242881927642538521 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1689815326215523290437937894101904200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2255461841764825258813806242881927642538521 : Int) * 1 * (1689815326215523290437937894101904200000000 : Int) = (2255461841764825258813806242881927642538521 : Int) * 211226915776940411304742236762738025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F01LogArgument / pow2z (3 : Int)) = N3.frac (2255461841764825258813806242881927642538521) (1689815326215523290437937894101904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (1689815326215523290437937894101904200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1689815326215523290437937894101904200000000 < (2255461841764825258813806242881927642538521 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G000082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 137 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2255461841764825258813806242881927642538521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G000082F01LogArgument (3) he hBridge42
theorem q11EdgeS005G000082F01LogDown_exact : rdn (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK) = q11EdgeS005G000082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogArgument = N3.frac (2255461841764825258813806242881927642538521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379630652431046580875875788203808400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2255461841764825258813806242881927642538521 : Int) * 1 * (3379630652431046580875875788203808400000000 : Int) = (2255461841764825258813806242881927642538521 : Int) * 211226915776940411304742236762738025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK) = N3.frac (2255461841764825258813806242881927642538521) (3379630652431046580875875788203808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3379630652431046580875875788203808400000000 : Nat) := by decide +kernel
  have hInt17 : (733780337576 : Int) * 3379630652431046580875875788203808400000000 ≤ (2255461841764825258813806242881927642538521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2255461841764825258813806242881927642538521 : Int) * 1099511627776 < ((733780337576 : Int)+1) * 3379630652431046580875875788203808400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK)) = N3.frac (733780337576) 1099511627776 := root129_rdn_cert (733780337576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F01LogDown = N3.frac (91722542197) (137438953472) := by simp only [q11EdgeS005G000082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (733780337576 : Int) * 137438953472 = (91722542197 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK)) = q11EdgeS005G000082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F01LogUp_exact : rup (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK) = q11EdgeS005G000082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogArgument = N3.frac (2255461841764825258813806242881927642538521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379630652431046580875875788203808400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2255461841764825258813806242881927642538521 : Int) * 1 * (3379630652431046580875875788203808400000000 : Int) = (2255461841764825258813806242881927642538521 : Int) * 211226915776940411304742236762738025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK) = N3.frac (2255461841764825258813806242881927642538521) (3379630652431046580875875788203808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3379630652431046580875875788203808400000000 : Nat) := by decide +kernel
  have hInt17 : ((733780337577 : Int)-1) * 3379630652431046580875875788203808400000000 < (2255461841764825258813806242881927642538521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2255461841764825258813806242881927642538521 : Int) * 1099511627776 ≤ (733780337577 : Int) * 3379630652431046580875875788203808400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK)) = N3.frac (733780337577) 1099511627776 := root129_rup_cert (733780337577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F01LogUp = N3.frac (733780337577) (1099511627776) := by simp only [q11EdgeS005G000082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (733780337577 : Int) * 1099511627776 = (733780337577 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082F01LogArgument / pow2z q11EdgeS005G000082F01LogK)) = q11EdgeS005G000082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F01LogY_exact : logCoordinate q11EdgeS005G000082F01LogDown = q11EdgeS005G000082F01LogY := by
  have hBridge1 : q11EdgeS005G000082F01LogDown = N3.frac (91722542197) (137438953472) := by simp only [q11EdgeS005G000082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((91722542197 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45716411275 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082F01LogDown - (1 : Rat)) = N3.frac (-45716411275) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((91722542197 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229161495669 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F01LogDown + (1 : Rat)) = N3.frac (229161495669) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-45716411275 : Int) * 137438953472 * (229161495669 : Int) = (-45716411275 : Int) * 137438953472 * (229161495669 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082F01LogDown - (1 : Rat)) / (q11EdgeS005G000082F01LogDown + (1 : Rat))) = N3.frac (-45716411275) (229161495669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082F01LogDown = ((q11EdgeS005G000082F01LogDown - (1 : Rat)) / (q11EdgeS005G000082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082F01LogDown = N3.frac (-45716411275) (229161495669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-45716411275 : Int) * 229161495669 = (-45716411275 : Int) * 229161495669 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082F01LogDown = q11EdgeS005G000082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082F01LogH0 : Rat := ((3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228 : Rat) / 3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853)
def q11EdgeS005G000082F01LogH1 : Rat := ((22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991 : Rat) / 65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973)
def q11EdgeS005G000082F01LogH2 : Rat := ((1275425641083014402366616686035503379446298891642791729888863414300768 : Rat) / 6195382271464181378764154233928059670160817703416449224035240403394465)
def q11EdgeS005G000082F01LogH3 : Rat := ((3478407291001152429128464243163315820905158159 : Rat) / 23594718925081346406628321950143058737063054613)
def q11EdgeS005G000082F01LogH4 : Rat := ((7363886597636650462516 : Rat) / 64184989118864907037019)
def q11EdgeS005G000082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F01LogP1 : Rat := ((2089990259864947125625 : Rat) / 52514991097253105757561)
def q11EdgeS005G000082F01LogP2 : Rat := ((4368059286330349215960732103876949531640625 : Rat) / 2757824289944572956618894773393344527708668721)
def q11EdgeS005G000082F01LogP3 : Rat := ((9129201362943062041697241832159108261882544954757623584228515625 : Rat) / 144827118034227616646434774299616979302460673586358553289135489949481)
def q11EdgeS005G000082F01LogP4 : Rat := ((19079941928896799716909321159881922424677469336351526007003715874013461548004150390625 : Rat) / 7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841)
def q11EdgeS005G000082F01LogP5 : Rat := ((39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625 : Rat) / 399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801)
def q11EdgeS005G000082F01LogP6 : Rat := ((83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625 : Rat) / 20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361)
theorem q11EdgeS005G000082F01LogH6_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 6 0 = q11EdgeS005G000082F01LogH6 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082F01LogH5_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 5 1 = q11EdgeS005G000082F01LogH5 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2089990259864947125625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52514991097253105757561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH6)) = q11EdgeS005G000082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 5 0 q11EdgeS005G000082F01LogH6 q11EdgeS005G000082F01LogH5 q11EdgeS005G000082F01LogH6_exact hBridge32
theorem q11EdgeS005G000082F01LogH4_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 4 2 = q11EdgeS005G000082F01LogH4 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH4 = N3.frac (7363886597636650462516) (64184989118864907037019) := by simp only [q11EdgeS005G000082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (577664902069784163333171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2089990259864947125625 : Int) * (1 : Int) * (577664902069784163333171 : Int) = (2089990259864947125625 : Int) * 52514991097253105757561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH5) = N3.frac (2089990259864947125625) (577664902069784163333171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (577664902069784163333171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (64184989118864907037019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 577664902069784163333171 + (2089990259864947125625 : Int) * 9) * (64184989118864907037019 : Int) = (7363886597636650462516 : Int) * 9 * 577664902069784163333171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH5)) = N3.frac (7363886597636650462516) (64184989118864907037019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64184989118864907037019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64184989118864907037019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7363886597636650462516 : Int) * 64184989118864907037019 = (7363886597636650462516 : Int) * 64184989118864907037019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH5)) = q11EdgeS005G000082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 4 1 q11EdgeS005G000082F01LogH5 q11EdgeS005G000082F01LogH4 q11EdgeS005G000082F01LogH5_exact hBridge32
theorem q11EdgeS005G000082F01LogH3_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 3 3 = q11EdgeS005G000082F01LogH3 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH3 = N3.frac (3478407291001152429128464243163315820905158159) (23594718925081346406628321950143058737063054613) := by simp only [q11EdgeS005G000082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F01LogH4 = N3.frac (7363886597636650462516) (64184989118864907037019) := by simp only [q11EdgeS005G000082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64184989118864907037019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3370674132154478058089760278591865533866150659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2089990259864947125625 : Int) * (7363886597636650462516 : Int) * (3370674132154478058089760278591865533866150659 : Int) = (15390451263810624434100566367350041005572500 : Int) * 52514991097253105757561 * 64184989118864907037019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH4) = N3.frac (15390451263810624434100566367350041005572500) (3370674132154478058089760278591865533866150659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3370674132154478058089760278591865533866150659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23594718925081346406628321950143058737063054613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3370674132154478058089760278591865533866150659 + (15390451263810624434100566367350041005572500 : Int) * 7) * (23594718925081346406628321950143058737063054613 : Int) = (3478407291001152429128464243163315820905158159 : Int) * 7 * 3370674132154478058089760278591865533866150659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH4)) = N3.frac (3478407291001152429128464243163315820905158159) (23594718925081346406628321950143058737063054613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23594718925081346406628321950143058737063054613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23594718925081346406628321950143058737063054613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3478407291001152429128464243163315820905158159 : Int) * 23594718925081346406628321950143058737063054613 = (3478407291001152429128464243163315820905158159 : Int) * 23594718925081346406628321950143058737063054613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH4)) = q11EdgeS005G000082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 3 2 q11EdgeS005G000082F01LogH4 q11EdgeS005G000082F01LogH3 q11EdgeS005G000082F01LogH4_exact hBridge32
theorem q11EdgeS005G000082F01LogH2_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 2 4 = q11EdgeS005G000082F01LogH2 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH2 = N3.frac (1275425641083014402366616686035503379446298891642791729888863414300768) (6195382271464181378764154233928059670160817703416449224035240403394465) := by simp only [q11EdgeS005G000082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F01LogH3 = N3.frac (3478407291001152429128464243163315820905158159) (23594718925081346406628321950143058737063054613) := by simp only [q11EdgeS005G000082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23594718925081346406628321950143058737063054613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1239076454292836275752830846785611934032163540683289844807048080678893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2089990259864947125625 : Int) * (3478407291001152429128464243163315820905158159 : Int) * (1239076454292836275752830846785611934032163540683289844807048080678893 : Int) = (7269837358035625322757167849978289082827070191900377016363066724375 : Int) * 52514991097253105757561 * 23594718925081346406628321950143058737063054613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH3) = N3.frac (7269837358035625322757167849978289082827070191900377016363066724375) (1239076454292836275752830846785611934032163540683289844807048080678893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1239076454292836275752830846785611934032163540683289844807048080678893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6195382271464181378764154233928059670160817703416449224035240403394465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1239076454292836275752830846785611934032163540683289844807048080678893 + (7269837358035625322757167849978289082827070191900377016363066724375 : Int) * 5) * (6195382271464181378764154233928059670160817703416449224035240403394465 : Int) = (1275425641083014402366616686035503379446298891642791729888863414300768 : Int) * 5 * 1239076454292836275752830846785611934032163540683289844807048080678893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH3)) = N3.frac (1275425641083014402366616686035503379446298891642791729888863414300768) (6195382271464181378764154233928059670160817703416449224035240403394465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6195382271464181378764154233928059670160817703416449224035240403394465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6195382271464181378764154233928059670160817703416449224035240403394465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1275425641083014402366616686035503379446298891642791729888863414300768 : Int) * 6195382271464181378764154233928059670160817703416449224035240403394465 = (1275425641083014402366616686035503379446298891642791729888863414300768 : Int) * 6195382271464181378764154233928059670160817703416449224035240403394465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH3)) = q11EdgeS005G000082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 2 3 q11EdgeS005G000082F01LogH3 q11EdgeS005G000082F01LogH2 q11EdgeS005G000082F01LogH3_exact hBridge32
theorem q11EdgeS005G000082F01LogH1_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 1 5 = q11EdgeS005G000082F01LogH1 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH1 = N3.frac (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991) (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973) := by simp only [q11EdgeS005G000082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F01LogH2 = N3.frac (1275425641083014402366616686035503379446298891642791729888863414300768) (6195382271464181378764154233928059670160817703416449224035240403394465) := by simp only [q11EdgeS005G000082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6195382271464181378764154233928059670160817703416449224035240403394465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2089990259864947125625 : Int) * (1275425641083014402366616686035503379446298891642791729888863414300768 : Int) * (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) = (533125433409101210701222327987709138249383444377596230680907945897596045423316960165996000 : Int) * 52514991097253105757561 * 6195382271464181378764154233928059670160817703416449224035240403394465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH2) = N3.frac (533125433409101210701222327987709138249383444377596230680907945897596045423316960165996000) (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 + (533125433409101210701222327987709138249383444377596230680907945897596045423316960165996000 : Int) * 3) * (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) = (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991 : Int) * 3 * 65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH2)) = N3.frac (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991) (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991 : Int) * 65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 = (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991 : Int) * 65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH2)) = q11EdgeS005G000082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 1 4 q11EdgeS005G000082F01LogH2 q11EdgeS005G000082F01LogH1 q11EdgeS005G000082F01LogH2_exact hBridge32
theorem q11EdgeS005G000082F01LogH0_exact : hsum (q11EdgeS005G000082F01LogY ^ 2) 0 6 = q11EdgeS005G000082F01LogH0 := by
  have hBridge1 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge8 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F01LogH0 = N3.frac (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228) (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853) := by simp only [q11EdgeS005G000082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F01LogH1 = N3.frac (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991) (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973) := by simp only [q11EdgeS005G000082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2089990259864947125625 : Int) * (22223155088743848489594000663855423781736710471360641766353284532379805924472651380148615991 : Int) * (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) = (46446177678942778005750907795272197685592757618426474860413144603891760765018016471581479048703866255737360869375 : Int) * 52514991097253105757561 * 65070088966004241836678335007603143930461981080949136607017129759446629637148003259947859973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH1) = N3.frac (46446177678942778005750907795272197685592757618426474860413144603891760765018016471581479048703866255737360869375) (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 + (46446177678942778005750907795272197685592757618426474860413144603891760765018016471581479048703866255737360869375 : Int) * 1) * (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) = (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228 : Int) * 1 * 3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH1)) = N3.frac (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228) (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228 : Int) * 3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 = (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228 : Int) * 3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F01LogY ^ 2) * q11EdgeS005G000082F01LogH1)) = q11EdgeS005G000082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 0 5 q11EdgeS005G000082F01LogH1 q11EdgeS005G000082F01LogH0 q11EdgeS005G000082F01LogH1_exact hBridge32
theorem q11EdgeS005G000082F01LogP0_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F01LogP0 := by
  have hBridge1 : q11EdgeS005G000082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082F01LogP1_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F01LogP1 := by
  have hBridge1 : q11EdgeS005G000082F01LogP1 = N3.frac (2089990259864947125625) (52514991097253105757561) := by simp only [q11EdgeS005G000082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge10 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2089990259864947125625 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 1 * 52514991097253105757561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogP0 * (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2089990259864947125625 : Int) * 52514991097253105757561 = (2089990259864947125625 : Int) * 52514991097253105757561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F01LogP0 * (q11EdgeS005G000082F01LogY ^ 2)) = q11EdgeS005G000082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 0 q11EdgeS005G000082F01LogP0 q11EdgeS005G000082F01LogP1 q11EdgeS005G000082F01LogP0_exact hBridge19
theorem q11EdgeS005G000082F01LogP2_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F01LogP2 := by
  have hBridge1 : q11EdgeS005G000082F01LogP2 = N3.frac (4368059286330349215960732103876949531640625) (2757824289944572956618894773393344527708668721) := by simp only [q11EdgeS005G000082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F01LogP1 = N3.frac (2089990259864947125625) (52514991097253105757561) := by simp only [q11EdgeS005G000082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge10 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge9.trans hBridge8
  have hInt11 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2757824289944572956618894773393344527708668721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2089990259864947125625 : Int) * (2089990259864947125625 : Int) * (2757824289944572956618894773393344527708668721 : Int) = (4368059286330349215960732103876949531640625 : Int) * 52514991097253105757561 * 52514991097253105757561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogP1 * (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (4368059286330349215960732103876949531640625) (2757824289944572956618894773393344527708668721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2757824289944572956618894773393344527708668721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2757824289944572956618894773393344527708668721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4368059286330349215960732103876949531640625 : Int) * 2757824289944572956618894773393344527708668721 = (4368059286330349215960732103876949531640625 : Int) * 2757824289944572956618894773393344527708668721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F01LogP1 * (q11EdgeS005G000082F01LogY ^ 2)) = q11EdgeS005G000082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 1 q11EdgeS005G000082F01LogP1 q11EdgeS005G000082F01LogP2 q11EdgeS005G000082F01LogP1_exact hBridge19
theorem q11EdgeS005G000082F01LogP3_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F01LogP3 := by
  have hBridge1 : q11EdgeS005G000082F01LogP3 = N3.frac (9129201362943062041697241832159108261882544954757623584228515625) (144827118034227616646434774299616979302460673586358553289135489949481) := by simp only [q11EdgeS005G000082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F01LogP2 = N3.frac (4368059286330349215960732103876949531640625) (2757824289944572956618894773393344527708668721) := by simp only [q11EdgeS005G000082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge10 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge9.trans hBridge8
  have hInt11 : (2757824289944572956618894773393344527708668721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (144827118034227616646434774299616979302460673586358553289135489949481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4368059286330349215960732103876949531640625 : Int) * (2089990259864947125625 : Int) * (144827118034227616646434774299616979302460673586358553289135489949481 : Int) = (9129201362943062041697241832159108261882544954757623584228515625 : Int) * 2757824289944572956618894773393344527708668721 * 52514991097253105757561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogP2 * (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (9129201362943062041697241832159108261882544954757623584228515625) (144827118034227616646434774299616979302460673586358553289135489949481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144827118034227616646434774299616979302460673586358553289135489949481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (144827118034227616646434774299616979302460673586358553289135489949481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9129201362943062041697241832159108261882544954757623584228515625 : Int) * 144827118034227616646434774299616979302460673586358553289135489949481 = (9129201362943062041697241832159108261882544954757623584228515625 : Int) * 144827118034227616646434774299616979302460673586358553289135489949481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F01LogP2 * (q11EdgeS005G000082F01LogY ^ 2)) = q11EdgeS005G000082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 2 q11EdgeS005G000082F01LogP2 q11EdgeS005G000082F01LogP3 q11EdgeS005G000082F01LogP2_exact hBridge19
theorem q11EdgeS005G000082F01LogP4_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F01LogP4 := by
  have hBridge1 : q11EdgeS005G000082F01LogP4 = N3.frac (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625) (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841) := by simp only [q11EdgeS005G000082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F01LogP3 = N3.frac (9129201362943062041697241832159108261882544954757623584228515625) (144827118034227616646434774299616979302460673586358553289135489949481) := by simp only [q11EdgeS005G000082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge10 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge9.trans hBridge8
  have hInt11 : (144827118034227616646434774299616979302460673586358553289135489949481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9129201362943062041697241832159108261882544954757623584228515625 : Int) * (2089990259864947125625 : Int) * (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 : Int) = (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625 : Int) * 144827118034227616646434774299616979302460673586358553289135489949481 * 52514991097253105757561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogP3 * (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625) (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625 : Int) * 7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 = (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625 : Int) * 7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F01LogP3 * (q11EdgeS005G000082F01LogY ^ 2)) = q11EdgeS005G000082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 3 q11EdgeS005G000082F01LogP3 q11EdgeS005G000082F01LogP4 q11EdgeS005G000082F01LogP3_exact hBridge19
theorem q11EdgeS005G000082F01LogP5_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F01LogP5 := by
  have hBridge1 : q11EdgeS005G000082F01LogP5 = N3.frac (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625) (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801) := by simp only [q11EdgeS005G000082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F01LogP4 = N3.frac (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625) (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841) := by simp only [q11EdgeS005G000082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge10 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge9.trans hBridge8
  have hInt11 : (7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19079941928896799716909321159881922424677469336351526007003715874013461548004150390625 : Int) * (2089990259864947125625 : Int) * (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 : Int) = (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625 : Int) * 7605594814208288006884480715174393446417634152318730252768235945909346321225091290123775841 * 52514991097253105757561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogP4 * (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625) (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625 : Int) * 399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 = (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625 : Int) * 399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F01LogP4 * (q11EdgeS005G000082F01LogY ^ 2)) = q11EdgeS005G000082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 4 q11EdgeS005G000082F01LogP4 q11EdgeS005G000082F01LogP5 q11EdgeS005G000082F01LogP4_exact hBridge19
theorem q11EdgeS005G000082F01LogP6_exact : (q11EdgeS005G000082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F01LogP6 := by
  have hBridge1 : q11EdgeS005G000082F01LogP6 = N3.frac (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625) (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361) := by simp only [q11EdgeS005G000082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F01LogP5 = N3.frac (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625) (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801) := by simp only [q11EdgeS005G000082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge10 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge9.trans hBridge8
  have hInt11 : (399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39876892790183122953105643852857830503779431995369891624599260697832103534121863406479947757816314697265625 : Int) * (2089990259864947125625 : Int) * (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 : Int) = (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625 : Int) * 399407743957462633622302581247278831915825513974305470084180448589181209004672347753526317502726848698694054883801 * 52514991097253105757561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F01LogP5 * (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625) (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625 : Int) * 20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 = (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625 : Int) * 20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F01LogP5 * (q11EdgeS005G000082F01LogY ^ 2)) = q11EdgeS005G000082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01LogY ^ 2) 5 q11EdgeS005G000082F01LogP5 q11EdgeS005G000082F01LogP6 q11EdgeS005G000082F01LogP5_exact hBridge19
def q11EdgeS005G000082F01LogPositive : QI := ⟨((2603838204735 : Rat) / 1099511627776), ((162739888023 : Rat) / 68719476736)⟩
theorem q11EdgeS005G000082F01LogPositive_exact : logPos q11EdgeS005G000082F01LogArgument q11EdgeS005G000082F01LogK = q11EdgeS005G000082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082F01LogArgument q11EdgeS005G000082F01LogK q11EdgeS005G000082F01LogDown q11EdgeS005G000082F01LogUp q11EdgeS005G000082F01LogY q11EdgeS005G000082F01LogH0 q11EdgeS005G000082F01LogP6 q11EdgeS005G000082F01LogPositive
    q11EdgeS005G000082F01LogDown_exact q11EdgeS005G000082F01LogUp_exact q11EdgeS005G000082F01LogY_exact q11EdgeS005G000082F01LogH0_exact q11EdgeS005G000082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F01LogDown = N3.frac (91722542197) (137438953472) := by simp only [q11EdgeS005G000082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F01LogUp = N3.frac (733780337577) (1099511627776) := by simp only [q11EdgeS005G000082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F01LogY = N3.frac (-45716411275) (229161495669) := by simp only [q11EdgeS005G000082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082F01LogH0 = N3.frac (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228) (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853) := by simp only [q11EdgeS005G000082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F01LogP6 = N3.frac (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625) (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361) := by simp only [q11EdgeS005G000082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (91722542197 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229161495669 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-45716411275 : Int) * 1 < (0 : Int) * 229161495669 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082F01LogY) = N3.frac (45716411275) (229161495669) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45716411275) (229161495669))
  have hInt18 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-45716411275 : Int) * (3463601320426123087885450769577546648520988821620817718913956982533553215582770325029528862127589127344564274875228 : Int) * (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) = (-158343422457233701339544237470772380589283395438894914939677803751161910290680666982915367980507636069902449025868072557395700 : Int) * 229161495669 * 3417155142747180309879699861782274450835396064002391244053543837929661454817752308557947383078885261088826914005853 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0) = N3.frac (-158343422457233701339544237470772380589283395438894914939677803751161910290680666982915367980507636069902449025868072557395700) (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-158343422457233701339544237470772380589283395438894914939677803751161910290680666982915367980507636069902449025868072557395700 : Int) * (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) = (-316686844914467402679088474941544761178566790877789829879355607502323820581361333965830735961015272139804898051736145114791400 : Int) * 1 * 783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) = N3.frac (-316686844914467402679088474941544761178566790877789829879355607502323820581361333965830735961015272139804898051736145114791400) (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4806638107602729216937824776487868730912190569936147531781509625009211751472128636389919480484841387455169438159183464169308391998114584830575997509 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45716411275 : Int) * (83342317525161461595915287866070783382266406490893472000688485706435530886884078259157758154568690640887075209677219390869140625 : Int) * (4806638107602729216937824776487868730912190569936147531781509625009211751472128636389919480484841387455169438159183464169308391998114584830575997509 : Int) = (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * 229161495669 * 20974894118100098150995476414883290097907894580787955049928294876096800116282054097252355983377640447735462620472776070312428363932169361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) = N3.frac (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875) (4806638107602729216937824776487868730912190569936147531781509625009211751472128636389919480484841387455169438159183464169308391998114584830575997509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (229161495669 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-45716411275 : Int) * (-45716411275 : Int) * (52514991097253105757561 : Int) = (2089990259864947125625 : Int) * 229161495669 * 229161495669 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) = N3.frac (2089990259864947125625) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082F01LogY ^ 2) = (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogY) := pow_two q11EdgeS005G000082F01LogY
  have hBridge39 : (q11EdgeS005G000082F01LogY ^ 2) = N3.frac (2089990259864947125625) (52514991097253105757561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 52514991097253105757561 - (2089990259864947125625 : Int) * 1) * (52514991097253105757561 : Int) = (50425000837388158631936 : Int) * 1 * 52514991097253105757561 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2)) = N3.frac (50425000837388158631936) (52514991097253105757561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4806638107602729216937824776487868730912190569936147531781509625009211751472128636389919480484841387455169438159183464169308391998114584830575997509 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (52514991097253105757561 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4615343648293359718269230118242100142618113276871112920351609955516410496580451203333050182227718158972837203351891875721952697986109647368050704384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (50425000837388158631936 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * 52514991097253105757561 * (4615343648293359718269230118242100142618113276871112920351609955516410496580451203333050182227718158972837203351891875721952697986109647368050704384 : Int) = (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * 4806638107602729216937824776487868730912190569936147531781509625009211751472128636389919480484841387455169438159183464169308391998114584830575997509 * (50425000837388158631936 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))) = N3.frac (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875) (4615343648293359718269230118242100142618113276871112920351609955516410496580451203333050182227718158972837203351891875721952697986109647368050704384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4615343648293359718269230118242100142618113276871112920351609955516410496580451203333050182227718158972837203351891875721952697986109647368050704384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * (2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 : Int) = (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * 1 * 4615343648293359718269230118242100142618113276871112920351609955516410496580451203333050182227718158972837203351891875721952697986109647368050704384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2)))) = N3.frac (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875) (2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G000082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G000082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G000082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((733780337577 : Int) * 137438953472 - (91722542197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082F01LogUp - q11EdgeS005G000082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (733780337576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (91722542197 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (733780337576 : Int) = (1 : Int) * 1099511627776 * (91722542197 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F01LogUp - q11EdgeS005G000082F01LogDown) / q11EdgeS005G000082F01LogDown) = N3.frac (1) (733780337576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-316686844914467402679088474941544761178566790877789829879355607502323820581361333965830735961015272139804898051736145114791400 : Int) * 2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 - (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * 783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657) * (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) = (-6532745925762440486406515424399316885087122064868741891839938984660823398494642126251469626081170824842290626668801560616224939847841851060817616925 : Int) * 783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 * 2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) = N3.frac (-6532745925762440486406515424399316885087122064868741891839938984660823398494642126251469626081170824842290626668801560616224939847841851060817616925) (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6532745925762440486406515424399316885087122064868741891839938984660823398494642126251469626081170824842290626668801560616224939847841851060817616925 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344) * (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 : Int) = (18241323563601816804285047691768289088512399706241056379802198074589220950672906180002335658658390681834951846639782417342824638536000575361436272876859702363115071 : Int) * 16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogK : Rat) * L2.lo)) = N3.frac (18241323563601816804285047691768289088512399706241056379802198074589220950672906180002335658658390681834951846639782417342824638536000575361436272876859702363115071) (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-316686844914467402679088474941544761178566790877789829879355607502323820581361333965830735961015272139804898051736145114791400 : Int) * 2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 + (3810111664591921539098981160145309051365126580754015508196171895712365644297758024944942106901247281577036861117460621671378612518310546875 : Int) * 783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657) * (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) = (-6532745872420877182119613877013580643052795345756969761283721869914416858521523106082857276851981328224828684590285504971776236448541275804469960675 : Int) * 783080383444959037344458917786838585186084968552783627879819708219819751404854584841916810862961848644355143078242917700150657 * 2307671824146679859134615059121050071309056638435556460175804977758205248290225601666525091113859079486418601675945937860976348993054823684025352192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) = N3.frac (-6532745872420877182119613877013580643052795345756969761283721869914416858521523106082857276851981328224828684590285504971776236448541275804469960675) (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (733780337576 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6532745872420877182119613877013580643052795345756969761283721869914416858521523106082857276851981328224828684590285504971776236448541275804469960675 : Int) * 733780337576 + (1 : Int) * 16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344) * (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) = (-6532745872398862824495383222516790211308511549536281539372520017417273196567615110517993055413592084375024067791297239174849627789638076200985436131 : Int) * 16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 * 733780337576 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogUp - q11EdgeS005G000082F01LogDown) / q11EdgeS005G000082F01LogDown)) = N3.frac (-6532745872398862824495383222516790211308511549536281539372520017417273196567615110517993055413592084375024067791297239174849627789638076200985436131) (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6532745872398862824495383222516790211308511549536281539372520017417273196567615110517993055413592084375024067791297239174849627789638076200985436131 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344) * (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 : Int) = (18241323589047553528173324274943296770280044463029238521327501225300159300783889816434366487906678386929255579239370990639846043233957738752520714331654364391977409 : Int) * 16153702769026759013942305413847350499163396469048895221230634844307436738031579211665675637797013556404930211731621565026834442951383765788177465344 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogUp - q11EdgeS005G000082F01LogDown) / q11EdgeS005G000082F01LogDown)) + ((q11EdgeS005G000082F01LogK : Rat) * L2.hi)) = N3.frac (18241323589047553528173324274943296770280044463029238521327501225300159300783889816434366487906678386929255579239370990639846043233957738752520714331654364391977409) (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2603838204735 : Int) * 7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 ≤ (18241323563601816804285047691768289088512399706241056379802198074589220950672906180002335658658390681834951846639782417342824638536000575361436272876859702363115071 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (18241323563601816804285047691768289088512399706241056379802198074589220950672906180002335658658390681834951846639782417342824638536000575361436272876859702363115071 : Int) * 1099511627776 < ((2603838204735 : Int)+1) * 7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogK : Rat) * L2.lo))) = N3.frac (2603838204735) 1099511627776 := root129_rdn_cert (2603838204735 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2603838208368 : Int)-1) * 7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 < (18241323589047553528173324274943296770280044463029238521327501225300159300783889816434366487906678386929255579239370990639846043233957738752520714331654364391977409 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (18241323589047553528173324274943296770280044463029238521327501225300159300783889816434366487906678386929255579239370990639846043233957738752520714331654364391977409 : Int) * 1099511627776 ≤ (2603838208368 : Int) * 7702685722840671069117691714214015245038698420071075068106954023507803315177716832955205744646555689051117997995196135056893559909526713270272000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogUp - q11EdgeS005G000082F01LogDown) / q11EdgeS005G000082F01LogDown)) + ((q11EdgeS005G000082F01LogK : Rat) * L2.hi))) = N3.frac (2603838208368) 1099511627776 := root129_rup_cert (2603838208368 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082F01LogPositive.lo = N3.frac (2603838204735) (1099511627776) := by simp only [q11EdgeS005G000082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082F01LogPositive.hi = N3.frac (162739888023) (68719476736) := by simp only [q11EdgeS005G000082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2603838204735 : Int) * 1099511627776 = (2603838204735 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogK : Rat) * L2.lo))) = q11EdgeS005G000082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2603838208368 : Int) * 68719476736 = (162739888023 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082F01LogY * q11EdgeS005G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F01LogY) * q11EdgeS005G000082F01LogP6) / ((1 : Rat) - (q11EdgeS005G000082F01LogY ^ 2))))) + ((q11EdgeS005G000082F01LogUp - q11EdgeS005G000082F01LogDown) / q11EdgeS005G000082F01LogDown)) + ((q11EdgeS005G000082F01LogK : Rat) * L2.hi))) = q11EdgeS005G000082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082F01LogValue : QI := ⟨((2603838204735 : Rat) / 1099511627776), ((162739888023 : Rat) / 68719476736)⟩
theorem q11EdgeS005G000082F01LogValue_exact : logI q11EdgeS005G000082F01LogArgument = q11EdgeS005G000082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082F01LogArgument q11EdgeS005G000082F01LogK q11EdgeS005G000082F01LogPositive q11EdgeS005G000082F01LogValue q11EdgeS005G000082F01LogK_exact q11EdgeS005G000082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F01LogArgument = N3.frac (2255461841764825258813806242881927642538521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (2255461841764825258813806242881927642538521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F01LogPositive.lo = N3.frac (2603838204735) (1099511627776) := by simp only [q11EdgeS005G000082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082F01LogPositive.hi = N3.frac (162739888023) (68719476736) := by simp only [q11EdgeS005G000082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082F01LogValue.lo = N3.frac (2603838204735) (1099511627776) := by simp only [q11EdgeS005G000082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082F01LogValue.hi = N3.frac (162739888023) (68719476736) := by simp only [q11EdgeS005G000082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2603838204735 : Int) * 1099511627776 = (2603838204735 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F01LogPositive.lo = q11EdgeS005G000082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (162739888023 : Int) * 68719476736 = (162739888023 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082F01LogPositive.hi = q11EdgeS005G000082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082F01AtanMagnitude : Rat := ((1419297879068514483461 : Rat) / 490973901787500000000)
def q11EdgeS005G000082F01AtanReduced : Rat := ((490973901787500000000 : Rat) / 1419297879068514483461)
def q11EdgeS005G000082F01AtanRatio : Rat := ((544597728081485516539 : Rat) / 6168165418061557933844)
def q11EdgeS005G000082F01AtanDown : Rat := ((97077736069 : Rat) / 1099511627776)
def q11EdgeS005G000082F01AtanUp : Rat := ((48538868035 : Rat) / 549755813888)
def q11EdgeS005G000082F01AtanIndex : Nat := 1
theorem q11EdgeS005G000082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082F01AtanArgument = q11EdgeS005G000082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082F01AtanArgument = N3.frac (1419297879068514483461) (490973901787500000000) := by simp only [q11EdgeS005G000082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (1419297879068514483461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082F01AtanMagnitude = N3.frac (1419297879068514483461) (490973901787500000000) := by simp only [q11EdgeS005G000082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1419297879068514483461 : Int) * 490973901787500000000 = (1419297879068514483461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F01AtanArgument = q11EdgeS005G000082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082F01AtanMagnitude = q11EdgeS005G000082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G000082F01AtanMagnitude = N3.frac (1419297879068514483461) (490973901787500000000) := by simp only [q11EdgeS005G000082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 490973901787500000000 < (1419297879068514483461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 490973901787500000000 * (1419297879068514483461 : Int) = (490973901787500000000 : Int) * 1 * (1419297879068514483461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082F01AtanMagnitude) = N3.frac (490973901787500000000) (1419297879068514483461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082F01AtanReduced = N3.frac (490973901787500000000) (1419297879068514483461) := by simp only [q11EdgeS005G000082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (490973901787500000000 : Int) * 1419297879068514483461 = (490973901787500000000 : Int) * 1419297879068514483461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082F01AtanMagnitude) = q11EdgeS005G000082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082F01AtanIndex_exact : atIdx q11EdgeS005G000082F01AtanReduced = q11EdgeS005G000082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G000082F01AtanReduced = N3.frac (490973901787500000000) (1419297879068514483461) := by simp only [q11EdgeS005G000082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1419297879068514483461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1419297879068514483461 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1419297879068514483461 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (490973901787500000000 : Int) * 8 < (3 : Int) * 1419297879068514483461 := by decide +kernel
  have hBridge25 : q11EdgeS005G000082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G000082F01AtanIndex]
theorem q11EdgeS005G000082F01AtanRatio_exact : (q11EdgeS005G000082F01AtanReduced - (q11EdgeS005G000082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082F01AtanReduced * ((q11EdgeS005G000082F01AtanIndex : Rat) / 4)) = q11EdgeS005G000082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G000082F01AtanReduced = N3.frac (490973901787500000000) (1419297879068514483461) := by simp only [q11EdgeS005G000082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G000082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G000082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5677191516274057933844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((490973901787500000000 : Int) * 4 - (1 : Int) * 1419297879068514483461) * (5677191516274057933844 : Int) = (544597728081485516539 : Int) * 1419297879068514483461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082F01AtanReduced - ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (544597728081485516539) (5677191516274057933844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (490973901787500000000 : Int) * (1 : Int) * (1419297879068514483461 : Int) = (122743475446875000000 : Int) * 1419297879068514483461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F01AtanReduced * ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (122743475446875000000) (1419297879068514483461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1419297879068514483461 + (122743475446875000000 : Int) * 1) * (1419297879068514483461 : Int) = (1542041354515389483461 : Int) * 1 * 1419297879068514483461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082F01AtanReduced * ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1542041354515389483461) (1419297879068514483461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5677191516274057933844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1419297879068514483461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6168165418061557933844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1542041354515389483461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (544597728081485516539 : Int) * 1419297879068514483461 * (6168165418061557933844 : Int) = (544597728081485516539 : Int) * 5677191516274057933844 * (1542041354515389483461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082F01AtanReduced - ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F01AtanReduced * ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (544597728081485516539) (6168165418061557933844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082F01AtanRatio = N3.frac (544597728081485516539) (6168165418061557933844) := by simp only [q11EdgeS005G000082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6168165418061557933844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6168165418061557933844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (544597728081485516539 : Int) * 6168165418061557933844 = (544597728081485516539 : Int) * 6168165418061557933844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082F01AtanReduced - ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F01AtanReduced * ((q11EdgeS005G000082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082F01AtanDown_exact : rdn q11EdgeS005G000082F01AtanRatio = q11EdgeS005G000082F01AtanDown := by
  have hBridge1 : q11EdgeS005G000082F01AtanRatio = N3.frac (544597728081485516539) (6168165418061557933844) := by simp only [q11EdgeS005G000082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6168165418061557933844 : Nat) := by decide +kernel
  have hInt3 : (97077736069 : Int) * 6168165418061557933844 ≤ (544597728081485516539 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (544597728081485516539 : Int) * 1099511627776 < ((97077736069 : Int)+1) * 6168165418061557933844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082F01AtanRatio) = N3.frac (97077736069) 1099511627776 := root129_rdn_cert (97077736069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97077736069 : Int) * 1099511627776 = (97077736069 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082F01AtanRatio) = q11EdgeS005G000082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082F01AtanUp_exact : rup q11EdgeS005G000082F01AtanRatio = q11EdgeS005G000082F01AtanUp := by
  have hBridge1 : q11EdgeS005G000082F01AtanRatio = N3.frac (544597728081485516539) (6168165418061557933844) := by simp only [q11EdgeS005G000082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6168165418061557933844 : Nat) := by decide +kernel
  have hInt3 : ((97077736070 : Int)-1) * 6168165418061557933844 < (544597728081485516539 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (544597728081485516539 : Int) * 1099511627776 ≤ (97077736070 : Int) * 6168165418061557933844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082F01AtanRatio) = N3.frac (97077736070) 1099511627776 := root129_rup_cert (97077736070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F01AtanUp = N3.frac (48538868035) (549755813888) := by simp only [q11EdgeS005G000082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97077736070 : Int) * 549755813888 = (48538868035 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082F01AtanRatio) = q11EdgeS005G000082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082F01AtanH0 : Rat := ((8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G000082F01AtanH1 : Rat := ((2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G000082F01AtanH2 : Rat := ((1217648296657787067121058421255790435000852498941199408967395626062142278893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G000082F01AtanH3 : Rat := ((143816994653885993539873751089342888867441005492175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G000082F01AtanH4 : Rat := ((13213367234198379109613087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G000082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F01AtanP1 : Rat := ((9424086840282423572761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G000082F01AtanP2 : Rat := ((88813412773184354150805208204931087861163121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G000082F01AtanP3 : Rat := ((836985314556337578191002896281727815305474225000975726569833347081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G000082F01AtanP4 : Rat := ((7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G000082F01AtanP5 : Rat := ((74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G000082F01AtanP6 : Rat := ((700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G000082F01AtanH6_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 6 0 = q11EdgeS005G000082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082F01AtanH5_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 5 1 = q11EdgeS005G000082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9424086840282423572761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH6)) = q11EdgeS005G000082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F01AtanDown ^ 2) 5 0 q11EdgeS005G000082F01AtanH6 q11EdgeS005G000082F01AtanH5 q11EdgeS005G000082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d1b26d6bd5f3604 : q11EdgeS005G000082F01AtanH4 = N3.frac (13213367234198379109613087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanH4_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 4 2 = q11EdgeS005G000082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH4 = N3.frac (13213367234198379109613087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d1b26d6bd5f3604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9424086840282423572761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9424086840282423572761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH5) = N3.frac (-9424086840282423572761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9424086840282423572761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13213367234198379109613087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH5)) = N3.frac (13213367234198379109613087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13213367234198379109613087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13213367234198379109613087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH5)) = q11EdgeS005G000082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F01AtanDown ^ 2) 4 1 q11EdgeS005G000082F01AtanH5 q11EdgeS005G000082F01AtanH4 q11EdgeS005G000082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4470a760c1b33a09 : q11EdgeS005G000082F01AtanH3 = N3.frac (143816994653885993539873751089342888867441005492175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanH3_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 3 3 = q11EdgeS005G000082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH3 = N3.frac (143816994653885993539873751089342888867441005492175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4470a760c1b33a09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F01AtanH4 = N3.frac (13213367234198379109613087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d1b26d6bd5f3604
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9424086840282423572761 : Int) * (13213367234198379109613087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-124523920267627908898721049938447154070902323207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH4) = N3.frac (-124523920267627908898721049938447154070902323207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-124523920267627908898721049938447154070902323207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143816994653885993539873751089342888867441005492175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH4)) = N3.frac (143816994653885993539873751089342888867441005492175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143816994653885993539873751089342888867441005492175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143816994653885993539873751089342888867441005492175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH4)) = q11EdgeS005G000082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F01AtanDown ^ 2) 3 2 q11EdgeS005G000082F01AtanH4 q11EdgeS005G000082F01AtanH3 q11EdgeS005G000082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4fb6c7019915a0ad : q11EdgeS005G000082F01AtanH2 = N3.frac (1217648296657787067121058421255790435000852498941199408967395626062142278893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanH2_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 2 4 = q11EdgeS005G000082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH2 = N3.frac (1217648296657787067121058421255790435000852498941199408967395626062142278893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fb6c7019915a0ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F01AtanH3 = N3.frac (143816994653885993539873751089342888867441005492175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4470a760c1b33a09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9424086840282423572761 : Int) * (143816994653885993539873751089342888867441005492175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1355343846726654656033349351810419293518768318720905802175494286728645175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH3) = N3.frac (-1355343846726654656033349351810419293518768318720905802175494286728645175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1355343846726654656033349351810419293518768318720905802175494286728645175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217648296657787067121058421255790435000852498941199408967395626062142278893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH3)) = N3.frac (1217648296657787067121058421255790435000852498941199408967395626062142278893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217648296657787067121058421255790435000852498941199408967395626062142278893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217648296657787067121058421255790435000852498941199408967395626062142278893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH3)) = q11EdgeS005G000082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F01AtanDown ^ 2) 2 3 q11EdgeS005G000082F01AtanH3 q11EdgeS005G000082F01AtanH2 q11EdgeS005G000082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae0def19e3367698 : q11EdgeS005G000082F01AtanH1 = N3.frac (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanH1_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 1 5 = q11EdgeS005G000082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH1 = N3.frac (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae0def19e3367698
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F01AtanH2 = N3.frac (1217648296657787067121058421255790435000852498941199408967395626062142278893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fb6c7019915a0ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9424086840282423572761 : Int) * (1217648296657787067121058421255790435000852498941199408967395626062142278893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11475223288624959665086201593496179946120275942964902390697159615384909527196965655930471540033573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH2) = N3.frac (-11475223288624959665086201593496179946120275942964902390697159615384909527196965655930471540033573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11475223288624959665086201593496179946120275942964902390697159615384909527196965655930471540033573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH2)) = N3.frac (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH2)) = q11EdgeS005G000082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F01AtanDown ^ 2) 1 4 q11EdgeS005G000082F01AtanH2 q11EdgeS005G000082F01AtanH1 q11EdgeS005G000082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7296aab50455170 : q11EdgeS005G000082F01AtanH0 = N3.frac (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanH0_exact : hsum (-q11EdgeS005G000082F01AtanDown ^ 2) 0 6 = q11EdgeS005G000082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge8 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (-9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F01AtanH0 = N3.frac (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7296aab50455170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F01AtanH1 = N3.frac (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae0def19e3367698
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9424086840282423572761 : Int) * (2455589803200026185501163869032336512420003447378969046898135897419278873749442869620590738871711707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23141691549469073107892149488869119298364689406876062511452770430758418501372205744047770886398278291216173502326530013027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH1) = N3.frac (-23141691549469073107892149488869119298364689406876062511452770430758418501372205744047770886398278291216173502326530013027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23141691549469073107892149488869119298364689406876062511452770430758418501372205744047770886398278291216173502326530013027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH1)) = N3.frac (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F01AtanDown ^ 2)) * q11EdgeS005G000082F01AtanH1)) = q11EdgeS005G000082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F01AtanDown ^ 2) 0 5 q11EdgeS005G000082F01AtanH1 q11EdgeS005G000082F01AtanH0 q11EdgeS005G000082F01AtanH1_exact hBridge33
theorem q11EdgeS005G000082F01AtanP0_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7f9f46853930809 : q11EdgeS005G000082F01AtanP1 = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanP1_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP1 = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7f9f46853930809
  have hBridge2 : q11EdgeS005G000082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge10 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9424086840282423572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F01AtanP0 * (q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9424086840282423572761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9424086840282423572761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F01AtanP0 * (q11EdgeS005G000082F01AtanDown ^ 2)) = q11EdgeS005G000082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01AtanDown ^ 2) 0 q11EdgeS005G000082F01AtanP0 q11EdgeS005G000082F01AtanP1 q11EdgeS005G000082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c93a096169444266 : q11EdgeS005G000082F01AtanP2 = N3.frac (88813412773184354150805208204931087861163121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanP2_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP2 = N3.frac (88813412773184354150805208204931087861163121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c93a096169444266
  have hBridge2 : q11EdgeS005G000082F01AtanP1 = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7f9f46853930809
  have hBridge3 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge10 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9424086840282423572761 : Int) * (9424086840282423572761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (88813412773184354150805208204931087861163121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F01AtanP1 * (q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (88813412773184354150805208204931087861163121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88813412773184354150805208204931087861163121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (88813412773184354150805208204931087861163121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F01AtanP1 * (q11EdgeS005G000082F01AtanDown ^ 2)) = q11EdgeS005G000082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01AtanDown ^ 2) 1 q11EdgeS005G000082F01AtanP1 q11EdgeS005G000082F01AtanP2 q11EdgeS005G000082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d6595eaec853e38 : q11EdgeS005G000082F01AtanP3 = N3.frac (836985314556337578191002896281727815305474225000975726569833347081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanP3_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP3 = N3.frac (836985314556337578191002896281727815305474225000975726569833347081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d6595eaec853e38
  have hBridge2 : q11EdgeS005G000082F01AtanP2 = N3.frac (88813412773184354150805208204931087861163121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c93a096169444266
  have hBridge3 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge10 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88813412773184354150805208204931087861163121 : Int) * (9424086840282423572761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (836985314556337578191002896281727815305474225000975726569833347081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F01AtanP2 * (q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (836985314556337578191002896281727815305474225000975726569833347081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836985314556337578191002896281727815305474225000975726569833347081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (836985314556337578191002896281727815305474225000975726569833347081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F01AtanP2 * (q11EdgeS005G000082F01AtanDown ^ 2)) = q11EdgeS005G000082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01AtanDown ^ 2) 2 q11EdgeS005G000082F01AtanP2 q11EdgeS005G000082F01AtanP3 q11EdgeS005G000082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da2dc9125e81e430 : q11EdgeS005G000082F01AtanP4 = N3.frac (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanP4_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP4 = N3.frac (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da2dc9125e81e430
  have hBridge2 : q11EdgeS005G000082F01AtanP3 = N3.frac (836985314556337578191002896281727815305474225000975726569833347081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d6595eaec853e38
  have hBridge3 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge10 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (836985314556337578191002896281727815305474225000975726569833347081 : Int) * (9424086840282423572761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F01AtanP3 * (q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F01AtanP3 * (q11EdgeS005G000082F01AtanDown ^ 2)) = q11EdgeS005G000082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01AtanDown ^ 2) 3 q11EdgeS005G000082F01AtanP3 q11EdgeS005G000082F01AtanP4 q11EdgeS005G000082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55d96e1b00f7366d : q11EdgeS005G000082F01AtanP5 = N3.frac (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanP5_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP5 = N3.frac (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55d96e1b00f7366d
  have hBridge2 : q11EdgeS005G000082F01AtanP4 = N3.frac (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da2dc9125e81e430
  have hBridge3 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge10 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7887822288420025792112791679698421269915854515791617501152377940628094683286974970460641 : Int) * (9424086840282423572761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F01AtanP4 * (q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F01AtanP4 * (q11EdgeS005G000082F01AtanDown ^ 2)) = q11EdgeS005G000082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01AtanDown ^ 2) 4 q11EdgeS005G000082F01AtanP4 q11EdgeS005G000082F01AtanP5 q11EdgeS005G000082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df011bc2992dd457 : q11EdgeS005G000082F01AtanP6 = N3.frac (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanP6_exact : (q11EdgeS005G000082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G000082F01AtanP6 = N3.frac (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df011bc2992dd457
  have hBridge2 : q11EdgeS005G000082F01AtanP5 = N3.frac (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55d96e1b00f7366d
  have hBridge3 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97077736069 : Int) * (97077736069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9424086840282423572761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F01AtanDown ^ 2) = (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanDown) := pow_two q11EdgeS005G000082F01AtanDown
  have hBridge10 : (q11EdgeS005G000082F01AtanDown ^ 2) = N3.frac (9424086840282423572761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74335522226785556411910166546335650739460234935687265033111974093830118051701898799353611812277916669150199801 : Int) * (9424086840282423572761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F01AtanP5 * (q11EdgeS005G000082F01AtanDown ^ 2)) = N3.frac (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F01AtanP5 * (q11EdgeS005G000082F01AtanDown ^ 2)) = q11EdgeS005G000082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F01AtanDown ^ 2) 5 q11EdgeS005G000082F01AtanP5 q11EdgeS005G000082F01AtanP6 q11EdgeS005G000082F01AtanP5_exact hBridge19
def q11EdgeS005G000082F01AtanSeries : QI := ⟨((13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251 : Rat) / (45045 * 2 ^ 520)), ((13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G000082F01AtanShifted : QI := ⟨((4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G000082F01AtanPositive : QI := ⟨((18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G000082F01AtanValue : QI := ⟨((170115660261 : Rat) / 137438953472), ((680462641045 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_69bda7d4df5deba8 : q11EdgeS005G000082F01AtanSeries.lo = N3.frac (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa6b702ec984862e : q11EdgeS005G000082F01AtanSeries.hi = N3.frac (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanSeries_exact : atser q11EdgeS005G000082F01AtanRatio = q11EdgeS005G000082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082F01AtanRatio q11EdgeS005G000082F01AtanDown q11EdgeS005G000082F01AtanUp q11EdgeS005G000082F01AtanH0 q11EdgeS005G000082F01AtanP6 q11EdgeS005G000082F01AtanSeries
    q11EdgeS005G000082F01AtanDown_exact q11EdgeS005G000082F01AtanUp_exact q11EdgeS005G000082F01AtanH0_exact q11EdgeS005G000082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F01AtanDown = N3.frac (97077736069) (1099511627776) := by simp only [q11EdgeS005G000082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F01AtanUp = N3.frac (48538868035) (549755813888) := by simp only [q11EdgeS005G000082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F01AtanH0 = N3.frac (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7296aab50455170
  have hBridge7 : q11EdgeS005G000082F01AtanP6 = N3.frac (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df011bc2992dd457
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97077736069 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (97077736069 : Int) * (8924354136021669190049867781501567025254065882746383409446781899982585591786982533647673378229279307634188317383243534534813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (866356095403000127296490065440955684187527665434390909486555054587915799775698864471361748047659587194594790275973720568721263106270097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanH0) = N3.frac (866356095403000127296490065440955684187527665434390909486555054587915799775698864471361748047659587194594790275973720568721263106270097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97077736069 : Int) * (700544416782971361453903723145973037365178123495262831869367945755705531416439481464748224361997968229788053199537955057535411220561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) = N3.frac (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) / (13 : Rat)) = N3.frac (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((866356095403000127296490065440955684187527665434390909486555054587915799775698864471361748047659587194594790275973720568721263106270097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanH0) - ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) / (13 : Rat))) = N3.frac (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((866356095403000127296490065440955684187527665434390909486555054587915799775698864471361748047659587194594790275973720568721263106270097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (68007265997068827880807665745301216881527037043845812964000023323921090329728499709346045652150434673325611772314076593823406360091001904114709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13615683285271858991463599066002821583894053674625096811890501074109780783448365653090057232348017820590288371452519821501848249438622109347735492581060267714621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanH0) + ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) / (13 : Rat))) = N3.frac (13615683285271858991463599066002821583894053674625096811890501074109780783448365653090057232348017820590288371452519821501848249438622109347735492581060267714621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((48538868035 : Int) * 1099511627776 - (97077736069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082F01AtanUp - q11EdgeS005G000082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13615683285271858991463599066002821583894053674625096811890501074109780783448365653090057232348017820590288371452519821501848249438622109347735492581060267714621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanH0) + ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F01AtanUp - q11EdgeS005G000082F01AtanDown)) = N3.frac (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082F01AtanSeries.lo = N3.frac (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69bda7d4df5deba8
  have hBridge52 : q11EdgeS005G000082F01AtanSeries.hi = N3.frac (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa6b702ec984862e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanH0) - ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) / (13 : Rat))) = q11EdgeS005G000082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanH0) + ((q11EdgeS005G000082F01AtanDown * q11EdgeS005G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F01AtanUp - q11EdgeS005G000082F01AtanDown)) = q11EdgeS005G000082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4d4bf1be230f5df : q11EdgeS005G000082F01AtanShifted.lo = N3.frac (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe174929eb7b604f : q11EdgeS005G000082F01AtanShifted.hi = N3.frac (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanShifted_exact : atanS q11EdgeS005G000082F01AtanReduced = q11EdgeS005G000082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082F01AtanReduced q11EdgeS005G000082F01AtanRatio q11EdgeS005G000082F01AtanIndex q11EdgeS005G000082F01AtanSeries q11EdgeS005G000082F01AtanShifted
    q11EdgeS005G000082F01AtanIndex_exact q11EdgeS005G000082F01AtanRatio_exact q11EdgeS005G000082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F01AtanSeries.lo = N3.frac (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69bda7d4df5deba8
  have hBridge9 : q11EdgeS005G000082F01AtanSeries.hi = N3.frac (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa6b702ec984862e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13615683285271387701110239379025607586770438737192107829523787222625940263286730879934072213845032052493918968940233675012266112887826913141660061937864752781251 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G000082F01AtanSeries.lo) = N3.frac (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13615683285412478154912582936065405631110086850867542415226844699600231508694690523065193574706337009002783367293414225614212010766947563412209033392682108692541 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G000082F01AtanSeries.hi) = N3.frac (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082F01AtanShifted.lo = N3.frac (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d4bf1be230f5df
  have hBridge21 : q11EdgeS005G000082F01AtanShifted.hi = N3.frac (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe174929eb7b604f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G000082F01AtanSeries.lo) = q11EdgeS005G000082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G000082F01AtanSeries.hi) = q11EdgeS005G000082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5dfab1d213839131 : q11EdgeS005G000082F01AtanPositive.lo = N3.frac (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62b25897f6bd8d99 : q11EdgeS005G000082F01AtanPositive.hi = N3.frac (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F01AtanPositive_exact : atanP q11EdgeS005G000082F01AtanMagnitude = q11EdgeS005G000082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082F01AtanMagnitude q11EdgeS005G000082F01AtanReduced q11EdgeS005G000082F01AtanShifted q11EdgeS005G000082F01AtanPositive
    q11EdgeS005G000082F01AtanReduced_exact q11EdgeS005G000082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F01AtanMagnitude = N3.frac (1419297879068514483461) (490973901787500000000) := by simp only [q11EdgeS005G000082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 490973901787500000000 < (1419297879068514483461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G000082F01AtanShifted.lo = N3.frac (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d4bf1be230f5df
  have hBridge24 : q11EdgeS005G000082F01AtanShifted.hi = N3.frac (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe174929eb7b604f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4910700191374474896902217207676076875038102199993863375438884904418351483205098670778507990520705120425069068458107782648318076419459416485082863467943890797878087883807535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F01AtanShifted.hi) = N3.frac (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4910700191361019462664587472908126687455036419814834297606189974335148507209640711636763934433454184548535074034548997111466364171062552021197448256813310646145891352094690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F01AtanShifted.lo) = N3.frac (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082F01AtanPositive.lo = N3.frac (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dfab1d213839131
  have hBridge46 : q11EdgeS005G000082F01AtanPositive.hi = N3.frac (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62b25897f6bd8d99
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F01AtanShifted.hi) = q11EdgeS005G000082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F01AtanShifted.lo) = q11EdgeS005G000082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082F01AtanValue_exact : atanI q11EdgeS005G000082F01AtanArgument = q11EdgeS005G000082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082F01AtanArgument q11EdgeS005G000082F01AtanMagnitude q11EdgeS005G000082F01AtanPositive q11EdgeS005G000082F01AtanValue
    q11EdgeS005G000082F01AtanMagnitude_exact q11EdgeS005G000082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F01AtanArgument = N3.frac (1419297879068514483461) (490973901787500000000) := by simp only [q11EdgeS005G000082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (1419297879068514483461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F01AtanPositive.lo = N3.frac (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dfab1d213839131
  have hBridge10 : q11EdgeS005G000082F01AtanPositive.hi = N3.frac (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62b25897f6bd8d99
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1360925282088 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13440021336721167752963735307255682055367078225176955795069400087656765063029933122855502088132150098462314703413909959589492421006255452816704781132265488072957197164899991552 rfl
  have hInt13 : (18250672787086022033070751420189321581891330613938063182448897422254265670979602981830097957179182231061607757539745311761911139040272678922020908510671053345606831848338476627 : Int) * 1099511627776 < ((1360925282088 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1304966656547003300510677682104238325792785871224029549158085879932269622874923409616188042749885177423854365238684380271526711104685300192013571394078703927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G000082F01AtanPositive.lo) = N3.frac (1360925282088) 1099511627776 := root129_rdn_cert (1360925282088 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1360925282090 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13489439825563616716256687127717243682820893328952773897010863267850578922959073138988598391245879474442478187338102756090846070366383681931697616324781197213317128443444330495 rfl
  have hInt17 : (18250672787099477467382106094923612624741768459063891862187391672819473573696198370809787186695957449600500202617714273678193696631932515085211419382356337262382620142683042221 : Int) * 1099511627776 ≤ (1360925282090 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1255548167704554337217725861642676698338970767448211447216622699738455762945783393483091739636155801443690881314491583770173061744557071077020736201562994786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G000082F01AtanPositive.hi) = N3.frac (1360925282090) 1099511627776 := root129_rup_cert (1360925282090 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082F01AtanValue.lo = N3.frac (170115660261) (137438953472) := by simp only [q11EdgeS005G000082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082F01AtanValue.hi = N3.frac (680462641045) (549755813888) := by simp only [q11EdgeS005G000082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1360925282088 : Int) * 137438953472 = (170115660261 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082F01AtanPositive.lo) = q11EdgeS005G000082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1360925282090 : Int) * 549755813888 = (680462641045 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082F01AtanPositive.hi) = q11EdgeS005G000082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082F01 : EV := ⟨⟨((1039455130399 : Rat) / 549755813888), ((2078910266411 : Rat) / 1099511627776)⟩, ⟨((2603838204735 : Rat) / 2199023255552), ((162739888023 : Rat) / 137438953472)⟩, ⟨((170115660261 : Rat) / 137438953472), ((680462641045 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G000082F01AtU_exact : edge q11EdgeS005G000082F01U q11EdgeS005G000082Y = q11EdgeS005G000082F01 := by
  refine q11Edge082_exact q11EdgeS005G000082F01U q11EdgeS005G000082Y q11EdgeS005G000082F01LogArgument q11EdgeS005G000082F01AtanArgument q11EdgeS005G000082F01LogValue q11EdgeS005G000082F01AtanValue q11EdgeS005G000082F01
    q11EdgeS005G000082F01LogArgument_exact q11EdgeS005G000082F01AtanArgument_exact q11EdgeS005G000082F01LogValue_exact q11EdgeS005G000082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F01U = N3.frac (1419297879068514483461) (459594294761086445000) := by simp only [q11EdgeS005G000082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (459594294761086445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (1419297879068514483461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082F01LogValue.lo = N3.frac (2603838204735) (1099511627776) := by simp only [q11EdgeS005G000082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082F01LogValue.hi = N3.frac (162739888023) (68719476736) := by simp only [q11EdgeS005G000082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2603838204735 : Int) * (2199023255552 : Int) = (2603838204735 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) = N3.frac (2603838204735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (162739888023 : Int) * (137438953472 : Int) = (162739888023 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) = N3.frac (162739888023) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082F01AtanValue.lo = N3.frac (170115660261) (137438953472) := by simp only [q11EdgeS005G000082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082F01AtanValue.hi = N3.frac (680462641045) (549755813888) := by simp only [q11EdgeS005G000082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2603838204735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (404814949183 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) - (1 : Rat)) = N3.frac (404814949183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1419297879068514483461 : Int) * (404814949183 : Int) * (1010658542298649812328398192640000 : Int) = (574552998790660369997564208962363 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) - (1 : Rat))) = N3.frac (574552998790660369997564208962363) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (170115660261 : Int) * (394788493085410082940780544 : Int) = (522014684209374566353359375 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.lo) = N3.frac (522014684209374566353359375) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((574552998790660369997564208962363 : Int) * 394788493085410082940780544 + (522014684209374566353359375 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (1910910590366659259862164208962363 : Int) * 1010658542298649812328398192640000 * 394788493085410082940780544 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.lo)) = N3.frac (1910910590366659259862164208962363) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((162739888023 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (25300934551 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) - (1 : Rat)) = N3.frac (25300934551) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1419297879068514483461 : Int) * (25300934551 : Int) * (63166158893665613270524887040000 : Int) = (35909562746685597790842332961011 : Int) * 459594294761086445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) - (1 : Rat))) = N3.frac (35909562746685597790842332961011) (63166158893665613270524887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (680462641045 : Int) * (1579153972341640331763122176 : Int) = (2088058736840566852299609375 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.hi) = N3.frac (2088058736840566852299609375) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((35909562746685597790842332961011 : Int) * 1579153972341640331763122176 + (2088058736840566852299609375 : Int) * 63166158893665613270524887040000) * (63166158893665613270524887040000 : Int) = (119431912220308271882826707961011 : Int) * 63166158893665613270524887040000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.hi)) = N3.frac (119431912220308271882826707961011) (63166158893665613270524887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt79 : (2078910260798 : Int) * 1010658542298649812328398192640000 ≤ (1910910590366659259862164208962363 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1910910590366659259862164208962363 : Int) * 1099511627776 < ((2078910260798 : Int)+1) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.lo))) = N3.frac (2078910260798) 1099511627776 := root129_rdn_cert (2078910260798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (63166158893665613270524887040000 : Nat) := by decide +kernel
  have hInt83 : ((2078910266411 : Int)-1) * 63166158893665613270524887040000 < (119431912220308271882826707961011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (119431912220308271882826707961011 : Int) * 1099511627776 ≤ (2078910266411 : Int) * 63166158893665613270524887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.hi))) = N3.frac (2078910266411) 1099511627776 := root129_rup_cert (2078910266411 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082F01.g.lo = N3.frac (1039455130399) (549755813888) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2078910260798 : Int) * 549755813888 = (1039455130399 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.lo))) = q11EdgeS005G000082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082F01.g.hi = N3.frac (2078910266411) (1099511627776) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2078910266411 : Int) * 1099511627776 = (2078910266411 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F01AtanValue.hi))) = q11EdgeS005G000082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082F01.l.lo = N3.frac (2603838204735) (2199023255552) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2603838204735 : Int) * 2199023255552 = (2603838204735 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.lo) = q11EdgeS005G000082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082F01.l.hi = N3.frac (162739888023) (137438953472) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (162739888023 : Int) * 137438953472 = (162739888023 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F01LogValue.hi) = q11EdgeS005G000082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082F01.a.lo = N3.frac (170115660261) (137438953472) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (170115660261 : Int) * 137438953472 = (170115660261 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082F01AtanValue.lo = q11EdgeS005G000082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082F01.a.hi = N3.frac (680462641045) (549755813888) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (680462641045 : Int) * 549755813888 = (680462641045 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082F01AtanValue.hi = q11EdgeS005G000082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082F01_exact : edge (q11EdgeS005G000082X + frequencyEdge 1) q11EdgeS005G000082Y = q11EdgeS005G000082F01 := by
  rw [q11EdgeS005G000082F01U_exact]
  exact q11EdgeS005G000082F01AtU_exact

end Li2Lean.P0.Q11Data
end
