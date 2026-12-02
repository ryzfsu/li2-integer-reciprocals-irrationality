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

def q11EdgeS005G000082F04U : Rat := ((2798080763351773818461 : Rat) / 459594294761086445000)
def q11EdgeS005G000082F04LogArgument : Rat := ((8070311330475686973544457800840632584408521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082F04AtanArgument : Rat := ((2798080763351773818461 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082F04U_exact : q11EdgeS005G000082X + frequencyEdge 4 = q11EdgeS005G000082F04U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 2 + (9 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (2798080763351773818461 : Int) * 459594294761086445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X + frequencyEdge 4) = N3.frac (2798080763351773818461) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082F04U = N3.frac (2798080763351773818461) (459594294761086445000) := by simp only [q11EdgeS005G000082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2798080763351773818461 : Int) * 459594294761086445000 = (2798080763351773818461 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X + frequencyEdge 4) = q11EdgeS005G000082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082F04LogArgument_exact : q11EdgeS005G000082F04U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082F04LogArgument := by
  have hBridge1 : q11EdgeS005G000082F04U = N3.frac (2798080763351773818461) (459594294761086445000) := by simp only [q11EdgeS005G000082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2798080763351773818461 : Int) * (2798080763351773818461 : Int) * (211226915776940411304742236762738025000000 : Int) = (7829255958239245277849301550840632584408521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04U * q11EdgeS005G000082F04U) = N3.frac (7829255958239245277849301550840632584408521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04U ^ 2) = (q11EdgeS005G000082F04U * q11EdgeS005G000082F04U) := pow_two q11EdgeS005G000082F04U
  have hBridge8 : (q11EdgeS005G000082F04U ^ 2) = N3.frac (7829255958239245277849301550840632584408521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7829255958239245277849301550840632584408521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (8070311330475686973544457800840632584408521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082F04U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (8070311330475686973544457800840632584408521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082F04LogArgument = N3.frac (8070311330475686973544457800840632584408521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8070311330475686973544457800840632584408521 : Int) * 211226915776940411304742236762738025000000 = (8070311330475686973544457800840632584408521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082F04U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082F04AtanArgument_exact : q11EdgeS005G000082F04U / q11EdgeS005G000082Y = q11EdgeS005G000082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G000082F04U = N3.frac (2798080763351773818461) (459594294761086445000) := by simp only [q11EdgeS005G000082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2798080763351773818461 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (2798080763351773818461 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04U / q11EdgeS005G000082Y) = N3.frac (2798080763351773818461) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082F04AtanArgument = N3.frac (2798080763351773818461) (490973901787500000000) := by simp only [q11EdgeS005G000082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2798080763351773818461 : Int) * 490973901787500000000 = (2798080763351773818461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F04U / q11EdgeS005G000082Y) = q11EdgeS005G000082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082F04LogK : Int := 5
def q11EdgeS005G000082F04LogDown : Rat := ((164097094849 : Rat) / 137438953472)
def q11EdgeS005G000082F04LogUp : Rat := ((1312776758793 : Rat) / 1099511627776)
def q11EdgeS005G000082F04LogY : Rat := ((26658141377 : Rat) / 301536048321)
theorem q11EdgeS005G000082F04LogK_exact : logRed q11EdgeS005G000082F04LogArgument = q11EdgeS005G000082F04LogK := by
  have hBridge1 : q11EdgeS005G000082F04LogArgument = N3.frac (8070311330475686973544457800840632584408521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-103369156521330070661534745080204933066119 : Int) * 8070311330475686973544457800840632584408521 + (3949408019462624477100469933833106126926824 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082F04LogArgument.num = (8070311330475686973544457800840632584408521 : Int) ∧ q11EdgeS005G000082F04LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (-103369156521330070661534745080204933066119) (3949408019462624477100469933833106126926824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8070311330475686973544457800840632584408521 := by decide +kernel
  have hInt6 : (8070311330475686973544457800840632584408521 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8070311330475686973544457800840632584408521 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6759261304862093161751751576407616800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8070311330475686973544457800840632584408521 : Int) * 1 * (6759261304862093161751751576407616800000000 : Int) = (8070311330475686973544457800840632584408521 : Int) * 211226915776940411304742236762738025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F04LogArgument / pow2z (5 : Int)) = N3.frac (8070311330475686973544457800840632584408521) (6759261304862093161751751576407616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6759261304862093161751751576407616800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8070311330475686973544457800840632584408521 : Int) * 3 ≤ (4 : Int) * 6759261304862093161751751576407616800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6759261304862093161751751576407616800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6759261304862093161751751576407616800000000 ≤ (8070311330475686973544457800840632584408521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 137 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8070311330475686973544457800840632584408521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G000082F04LogDown_exact : rdn (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK) = q11EdgeS005G000082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogArgument = N3.frac (8070311330475686973544457800840632584408521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6759261304862093161751751576407616800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8070311330475686973544457800840632584408521 : Int) * 1 * (6759261304862093161751751576407616800000000 : Int) = (8070311330475686973544457800840632584408521 : Int) * 211226915776940411304742236762738025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK) = N3.frac (8070311330475686973544457800840632584408521) (6759261304862093161751751576407616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6759261304862093161751751576407616800000000 : Nat) := by decide +kernel
  have hInt17 : (1312776758792 : Int) * 6759261304862093161751751576407616800000000 ≤ (8070311330475686973544457800840632584408521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8070311330475686973544457800840632584408521 : Int) * 1099511627776 < ((1312776758792 : Int)+1) * 6759261304862093161751751576407616800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK)) = N3.frac (1312776758792) 1099511627776 := root129_rdn_cert (1312776758792 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F04LogDown = N3.frac (164097094849) (137438953472) := by simp only [q11EdgeS005G000082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1312776758792 : Int) * 137438953472 = (164097094849 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK)) = q11EdgeS005G000082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F04LogUp_exact : rup (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK) = q11EdgeS005G000082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogArgument = N3.frac (8070311330475686973544457800840632584408521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6759261304862093161751751576407616800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8070311330475686973544457800840632584408521 : Int) * 1 * (6759261304862093161751751576407616800000000 : Int) = (8070311330475686973544457800840632584408521 : Int) * 211226915776940411304742236762738025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK) = N3.frac (8070311330475686973544457800840632584408521) (6759261304862093161751751576407616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6759261304862093161751751576407616800000000 : Nat) := by decide +kernel
  have hInt17 : ((1312776758793 : Int)-1) * 6759261304862093161751751576407616800000000 < (8070311330475686973544457800840632584408521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8070311330475686973544457800840632584408521 : Int) * 1099511627776 ≤ (1312776758793 : Int) * 6759261304862093161751751576407616800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK)) = N3.frac (1312776758793) 1099511627776 := root129_rup_cert (1312776758793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F04LogUp = N3.frac (1312776758793) (1099511627776) := by simp only [q11EdgeS005G000082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1312776758793 : Int) * 1099511627776 = (1312776758793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082F04LogArgument / pow2z q11EdgeS005G000082F04LogK)) = q11EdgeS005G000082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F04LogY_exact : logCoordinate q11EdgeS005G000082F04LogDown = q11EdgeS005G000082F04LogY := by
  have hBridge1 : q11EdgeS005G000082F04LogDown = N3.frac (164097094849) (137438953472) := by simp only [q11EdgeS005G000082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((164097094849 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (26658141377 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082F04LogDown - (1 : Rat)) = N3.frac (26658141377) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((164097094849 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (301536048321 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F04LogDown + (1 : Rat)) = N3.frac (301536048321) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26658141377 : Int) * 137438953472 * (301536048321 : Int) = (26658141377 : Int) * 137438953472 * (301536048321 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082F04LogDown - (1 : Rat)) / (q11EdgeS005G000082F04LogDown + (1 : Rat))) = N3.frac (26658141377) (301536048321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082F04LogDown = ((q11EdgeS005G000082F04LogDown - (1 : Rat)) / (q11EdgeS005G000082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082F04LogDown = N3.frac (26658141377) (301536048321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26658141377 : Int) * 301536048321 = (26658141377 : Int) * 301536048321 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082F04LogDown = q11EdgeS005G000082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082F04LogH0 : Rat := ((342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116 : Rat) / 341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055)
def q11EdgeS005G000082F04LogH1 : Rat := ((1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109 : Rat) / 3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855)
def q11EdgeS005G000082F04LogH2 : Rat := ((8314970503779560208056418128936469624255340333848281198054990176055456 : Rat) / 41342632189659443812999342414423945502451522572192611920287439857225655)
def q11EdgeS005G000082F04LogH3 : Rat := ((91495247047459721988883268078617683501170211895 : Rat) / 636572218844084005966166552621556360265043695437)
def q11EdgeS005G000082F04LogH4 : Rat := ((111839975702508221246068 : Rat) / 1000163872807488916109451)
def q11EdgeS005G000082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F04LogP1 : Rat := ((710656501676119456129 : Rat) / 90923988437044446919041)
def q11EdgeS005G000082F04LogP2 : Rat := ((505032663374540375358453808214174755664641 : Rat) / 8267171673299792285274890293786446237208359681)
def q11EdgeS005G000082F04LogP3 : Rat := ((358904745785924125323639980528319792695300411029679534836034689 : Rat) / 751684221630171705690897134807708100044573137676229307641589815585921)
def q11EdgeS005G000082F04LogP4 : Rat := ((255057991075181815476879505423443375027295277565546406297541100769864672117657658881 : Rat) / 68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761)
def q11EdgeS005G000082F04LogP5 : Rat := ((181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649 : Rat) / 6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201)
def q11EdgeS005G000082F04LogP6 : Rat := ((128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721 : Rat) / 565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241)
theorem q11EdgeS005G000082F04LogH6_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 6 0 = q11EdgeS005G000082F04LogH6 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082F04LogH5_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 5 1 = q11EdgeS005G000082F04LogH5 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (710656501676119456129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 90923988437044446919041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH6)) = q11EdgeS005G000082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 5 0 q11EdgeS005G000082F04LogH6 q11EdgeS005G000082F04LogH5 q11EdgeS005G000082F04LogH6_exact hBridge32
theorem q11EdgeS005G000082F04LogH4_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 4 2 = q11EdgeS005G000082F04LogH4 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH4 = N3.frac (111839975702508221246068) (1000163872807488916109451) := by simp only [q11EdgeS005G000082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1000163872807488916109451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (710656501676119456129 : Int) * (1 : Int) * (1000163872807488916109451 : Int) = (710656501676119456129 : Int) * 90923988437044446919041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH5) = N3.frac (710656501676119456129) (1000163872807488916109451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1000163872807488916109451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1000163872807488916109451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1000163872807488916109451 + (710656501676119456129 : Int) * 9) * (1000163872807488916109451 : Int) = (111839975702508221246068 : Int) * 9 * 1000163872807488916109451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH5)) = N3.frac (111839975702508221246068) (1000163872807488916109451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1000163872807488916109451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1000163872807488916109451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (111839975702508221246068 : Int) * 1000163872807488916109451 = (111839975702508221246068 : Int) * 1000163872807488916109451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH5)) = q11EdgeS005G000082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 4 1 q11EdgeS005G000082F04LogH5 q11EdgeS005G000082F04LogH4 q11EdgeS005G000082F04LogH5_exact hBridge32
theorem q11EdgeS005G000082F04LogH3_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 3 3 = q11EdgeS005G000082F04LogH3 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH3 = N3.frac (91495247047459721988883268078617683501170211895) (636572218844084005966166552621556360265043695437) := by simp only [q11EdgeS005G000082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F04LogH4 = N3.frac (111839975702508221246068) (1000163872807488916109451) := by simp only [q11EdgeS005G000082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1000163872807488916109451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (90938888406297715138023793231650908609291956491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (710656501676119456129 : Int) * (111839975702508221246068 : Int) * (90938888406297715138023793231650908609291956491 : Int) = (79479805880286692979924978138110698839750772 : Int) * 90923988437044446919041 * 1000163872807488916109451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH4) = N3.frac (79479805880286692979924978138110698839750772) (90938888406297715138023793231650908609291956491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (90938888406297715138023793231650908609291956491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (636572218844084005966166552621556360265043695437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 90938888406297715138023793231650908609291956491 + (79479805880286692979924978138110698839750772 : Int) * 7) * (636572218844084005966166552621556360265043695437 : Int) = (91495247047459721988883268078617683501170211895 : Int) * 7 * 90938888406297715138023793231650908609291956491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH4)) = N3.frac (91495247047459721988883268078617683501170211895) (636572218844084005966166552621556360265043695437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636572218844084005966166552621556360265043695437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (636572218844084005966166552621556360265043695437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (91495247047459721988883268078617683501170211895 : Int) * 636572218844084005966166552621556360265043695437 = (91495247047459721988883268078617683501170211895 : Int) * 636572218844084005966166552621556360265043695437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH4)) = q11EdgeS005G000082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 3 2 q11EdgeS005G000082F04LogH4 q11EdgeS005G000082F04LogH3 q11EdgeS005G000082F04LogH4_exact hBridge32
theorem q11EdgeS005G000082F04LogH2_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 2 4 = q11EdgeS005G000082F04LogH2 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH2 = N3.frac (8314970503779560208056418128936469624255340333848281198054990176055456) (41342632189659443812999342414423945502451522572192611920287439857225655) := by simp only [q11EdgeS005G000082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F04LogH3 = N3.frac (91495247047459721988883268078617683501170211895) (636572218844084005966166552621556360265043695437) := by simp only [q11EdgeS005G000082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (636572218844084005966166552621556360265043695437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8268526437931888762599868482884789100490304514438522384057487971445131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (710656501676119456129 : Int) * (91495247047459721988883268078617683501170211895 : Int) * (8268526437931888762599868482884789100490304514438522384057487971445131 : Int) = (9288813169534289091309929210336104753007163881951762799500440922065 : Int) * 90923988437044446919041 * 636572218844084005966166552621556360265043695437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH3) = N3.frac (9288813169534289091309929210336104753007163881951762799500440922065) (8268526437931888762599868482884789100490304514438522384057487971445131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8268526437931888762599868482884789100490304514438522384057487971445131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41342632189659443812999342414423945502451522572192611920287439857225655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8268526437931888762599868482884789100490304514438522384057487971445131 + (9288813169534289091309929210336104753007163881951762799500440922065 : Int) * 5) * (41342632189659443812999342414423945502451522572192611920287439857225655 : Int) = (8314970503779560208056418128936469624255340333848281198054990176055456 : Int) * 5 * 8268526437931888762599868482884789100490304514438522384057487971445131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH3)) = N3.frac (8314970503779560208056418128936469624255340333848281198054990176055456) (41342632189659443812999342414423945502451522572192611920287439857225655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41342632189659443812999342414423945502451522572192611920287439857225655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41342632189659443812999342414423945502451522572192611920287439857225655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8314970503779560208056418128936469624255340333848281198054990176055456 : Int) * 41342632189659443812999342414423945502451522572192611920287439857225655 = (8314970503779560208056418128936469624255340333848281198054990176055456 : Int) * 41342632189659443812999342414423945502451522572192611920287439857225655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH3)) = q11EdgeS005G000082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 2 3 q11EdgeS005G000082F04LogH3 q11EdgeS005G000082F04LogH2 q11EdgeS005G000082F04LogH3_exact hBridge32
theorem q11EdgeS005G000082F04LogH1_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 1 5 = q11EdgeS005G000082F04LogH1 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH1 = N3.frac (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109) (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855) := by simp only [q11EdgeS005G000082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F04LogH2 = N3.frac (8314970503779560208056418128936469624255340333848281198054990176055456) (41342632189659443812999342414423945502451522572192611920287439857225655) := by simp only [q11EdgeS005G000082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41342632189659443812999342414423945502451522572192611920287439857225655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (710656501676119456129 : Int) * (8314970503779560208056418128936469624255340333848281198054990176055456 : Int) * (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) = (5909087849756102867520319504880873863950426531761641074219144497335340833388508869263089824 : Int) * 90923988437044446919041 * 41342632189659443812999342414423945502451522572192611920287439857225655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH2) = N3.frac (5909087849756102867520319504880873863950426531761641074219144497335340833388508869263089824) (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 + (5909087849756102867520319504880873863950426531761641074219144497335340833388508869263089824 : Int) * 3) * (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) = (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109 : Int) * 3 * 3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH2)) = N3.frac (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109) (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109 : Int) * 3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 = (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109 : Int) * 3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH2)) = q11EdgeS005G000082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 1 4 q11EdgeS005G000082F04LogH2 q11EdgeS005G000082F04LogH1 q11EdgeS005G000082F04LogH2_exact hBridge32
theorem q11EdgeS005G000082F04LogH0_exact : hsum (q11EdgeS005G000082F04LogY ^ 2) 0 6 = q11EdgeS005G000082F04LogH0 := by
  have hBridge1 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge8 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F04LogH0 = N3.frac (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116) (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055) := by simp only [q11EdgeS005G000082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F04LogH1 = N3.frac (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109) (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855) := by simp only [q11EdgeS005G000082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (710656501676119456129 : Int) * (1258921424906281707149813330782948858196117270559589908696831469962201252001566675631480822109 : Int) * (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) = (894660695709013680040173927091159465960439227031928829499653594783403004621667730913412259872472751684230878756061 : Int) * 90923988437044446919041 * 3759037011169576812846879033834203952996500532083484802867836976394597733504534500286653196855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH1) = N3.frac (894660695709013680040173927091159465960439227031928829499653594783403004621667730913412259872472751684230878756061) (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 + (894660695709013680040173927091159465960439227031928829499653594783403004621667730913412259872472751684230878756061 : Int) * 1) * (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) = (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116 : Int) * 1 * 341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH1)) = N3.frac (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116) (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116 : Int) * 341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 = (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116 : Int) * 341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F04LogY ^ 2) * q11EdgeS005G000082F04LogH1)) = q11EdgeS005G000082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 0 5 q11EdgeS005G000082F04LogH1 q11EdgeS005G000082F04LogH0 q11EdgeS005G000082F04LogH1_exact hBridge32
theorem q11EdgeS005G000082F04LogP0_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F04LogP0 := by
  have hBridge1 : q11EdgeS005G000082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082F04LogP1_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F04LogP1 := by
  have hBridge1 : q11EdgeS005G000082F04LogP1 = N3.frac (710656501676119456129) (90923988437044446919041) := by simp only [q11EdgeS005G000082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge10 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (710656501676119456129 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 1 * 90923988437044446919041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogP0 * (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (710656501676119456129 : Int) * 90923988437044446919041 = (710656501676119456129 : Int) * 90923988437044446919041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F04LogP0 * (q11EdgeS005G000082F04LogY ^ 2)) = q11EdgeS005G000082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 0 q11EdgeS005G000082F04LogP0 q11EdgeS005G000082F04LogP1 q11EdgeS005G000082F04LogP0_exact hBridge19
theorem q11EdgeS005G000082F04LogP2_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F04LogP2 := by
  have hBridge1 : q11EdgeS005G000082F04LogP2 = N3.frac (505032663374540375358453808214174755664641) (8267171673299792285274890293786446237208359681) := by simp only [q11EdgeS005G000082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F04LogP1 = N3.frac (710656501676119456129) (90923988437044446919041) := by simp only [q11EdgeS005G000082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge10 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge9.trans hBridge8
  have hInt11 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8267171673299792285274890293786446237208359681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (710656501676119456129 : Int) * (710656501676119456129 : Int) * (8267171673299792285274890293786446237208359681 : Int) = (505032663374540375358453808214174755664641 : Int) * 90923988437044446919041 * 90923988437044446919041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogP1 * (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (505032663374540375358453808214174755664641) (8267171673299792285274890293786446237208359681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8267171673299792285274890293786446237208359681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8267171673299792285274890293786446237208359681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (505032663374540375358453808214174755664641 : Int) * 8267171673299792285274890293786446237208359681 = (505032663374540375358453808214174755664641 : Int) * 8267171673299792285274890293786446237208359681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F04LogP1 * (q11EdgeS005G000082F04LogY ^ 2)) = q11EdgeS005G000082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 1 q11EdgeS005G000082F04LogP1 q11EdgeS005G000082F04LogP2 q11EdgeS005G000082F04LogP1_exact hBridge19
theorem q11EdgeS005G000082F04LogP3_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F04LogP3 := by
  have hBridge1 : q11EdgeS005G000082F04LogP3 = N3.frac (358904745785924125323639980528319792695300411029679534836034689) (751684221630171705690897134807708100044573137676229307641589815585921) := by simp only [q11EdgeS005G000082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F04LogP2 = N3.frac (505032663374540375358453808214174755664641) (8267171673299792285274890293786446237208359681) := by simp only [q11EdgeS005G000082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge10 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge9.trans hBridge8
  have hInt11 : (8267171673299792285274890293786446237208359681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (751684221630171705690897134807708100044573137676229307641589815585921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (505032663374540375358453808214174755664641 : Int) * (710656501676119456129 : Int) * (751684221630171705690897134807708100044573137676229307641589815585921 : Int) = (358904745785924125323639980528319792695300411029679534836034689 : Int) * 8267171673299792285274890293786446237208359681 * 90923988437044446919041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogP2 * (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (358904745785924125323639980528319792695300411029679534836034689) (751684221630171705690897134807708100044573137676229307641589815585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751684221630171705690897134807708100044573137676229307641589815585921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (751684221630171705690897134807708100044573137676229307641589815585921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (358904745785924125323639980528319792695300411029679534836034689 : Int) * 751684221630171705690897134807708100044573137676229307641589815585921 = (358904745785924125323639980528319792695300411029679534836034689 : Int) * 751684221630171705690897134807708100044573137676229307641589815585921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F04LogP2 * (q11EdgeS005G000082F04LogY ^ 2)) = q11EdgeS005G000082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 2 q11EdgeS005G000082F04LogP2 q11EdgeS005G000082F04LogP3 q11EdgeS005G000082F04LogP2_exact hBridge19
theorem q11EdgeS005G000082F04LogP4_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F04LogP4 := by
  have hBridge1 : q11EdgeS005G000082F04LogP4 = N3.frac (255057991075181815476879505423443375027295277565546406297541100769864672117657658881) (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761) := by simp only [q11EdgeS005G000082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F04LogP3 = N3.frac (358904745785924125323639980528319792695300411029679534836034689) (751684221630171705690897134807708100044573137676229307641589815585921) := by simp only [q11EdgeS005G000082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge10 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge9.trans hBridge8
  have hInt11 : (751684221630171705690897134807708100044573137676229307641589815585921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (358904745785924125323639980528319792695300411029679534836034689 : Int) * (710656501676119456129 : Int) * (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 : Int) = (255057991075181815476879505423443375027295277565546406297541100769864672117657658881 : Int) * 751684221630171705690897134807708100044573137676229307641589815585921 * 90923988437044446919041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogP3 * (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (255057991075181815476879505423443375027295277565546406297541100769864672117657658881) (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (255057991075181815476879505423443375027295277565546406297541100769864672117657658881 : Int) * 68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 = (255057991075181815476879505423443375027295277565546406297541100769864672117657658881 : Int) * 68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F04LogP3 * (q11EdgeS005G000082F04LogY ^ 2)) = q11EdgeS005G000082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 3 q11EdgeS005G000082F04LogP3 q11EdgeS005G000082F04LogP4 q11EdgeS005G000082F04LogP3_exact hBridge19
theorem q11EdgeS005G000082F04LogP5_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F04LogP5 := by
  have hBridge1 : q11EdgeS005G000082F04LogP5 = N3.frac (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649) (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201) := by simp only [q11EdgeS005G000082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F04LogP4 = N3.frac (255057991075181815476879505423443375027295277565546406297541100769864672117657658881) (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761) := by simp only [q11EdgeS005G000082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge10 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge9.trans hBridge8
  have hInt11 : (68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (255057991075181815476879505423443375027295277565546406297541100769864672117657658881 : Int) * (710656501676119456129 : Int) * (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 : Int) = (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649 : Int) * 68346127475810487506306891524258253690845464219699723688506126843538140609173354550666421761 * 90923988437044446919041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogP4 * (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649) (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649 : Int) * 6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 = (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649 : Int) * 6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F04LogP4 * (q11EdgeS005G000082F04LogY ^ 2)) = q11EdgeS005G000082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 4 q11EdgeS005G000082F04LogP4 q11EdgeS005G000082F04LogP5 q11EdgeS005G000082F04LogP4_exact hBridge19
theorem q11EdgeS005G000082F04LogP6_exact : (q11EdgeS005G000082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F04LogP6 := by
  have hBridge1 : q11EdgeS005G000082F04LogP6 = N3.frac (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721) (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241) := by simp only [q11EdgeS005G000082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F04LogP5 = N3.frac (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649) (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201) := by simp only [q11EdgeS005G000082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge10 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge9.trans hBridge8
  have hInt11 : (6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181258619662027607132734100752853398249493482018438070850042254951404383733191737481344642401033126731649 : Int) * (710656501676119456129 : Int) * (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 : Int) = (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721 : Int) * 6214302504327358538021463983949122327972724637155247952056841122781630306639005441902946665352977036937608327651201 * 90923988437044446919041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F04LogP5 * (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721) (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721 : Int) * 565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 = (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721 : Int) * 565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F04LogP5 * (q11EdgeS005G000082F04LogY ^ 2)) = q11EdgeS005G000082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04LogY ^ 2) 5 q11EdgeS005G000082F04LogP5 q11EdgeS005G000082F04LogP6 q11EdgeS005G000082F04LogP5_exact hBridge19
def q11EdgeS005G000082F04LogPositive : QI := ⟨((4005536641747 : Rat) / 1099511627776), ((4005536641749 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082F04LogPositive_exact : logPos q11EdgeS005G000082F04LogArgument q11EdgeS005G000082F04LogK = q11EdgeS005G000082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082F04LogArgument q11EdgeS005G000082F04LogK q11EdgeS005G000082F04LogDown q11EdgeS005G000082F04LogUp q11EdgeS005G000082F04LogY q11EdgeS005G000082F04LogH0 q11EdgeS005G000082F04LogP6 q11EdgeS005G000082F04LogPositive
    q11EdgeS005G000082F04LogDown_exact q11EdgeS005G000082F04LogUp_exact q11EdgeS005G000082F04LogY_exact q11EdgeS005G000082F04LogH0_exact q11EdgeS005G000082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F04LogDown = N3.frac (164097094849) (137438953472) := by simp only [q11EdgeS005G000082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F04LogUp = N3.frac (1312776758793) (1099511627776) := by simp only [q11EdgeS005G000082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F04LogY = N3.frac (26658141377) (301536048321) := by simp only [q11EdgeS005G000082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082F04LogH0 = N3.frac (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116) (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055) := by simp only [q11EdgeS005G000082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F04LogP6 = N3.frac (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721) (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241) := by simp only [q11EdgeS005G000082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (164097094849 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (301536048321 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 301536048321 ≤ (26658141377 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26658141377 : Int) * (342681298433713733271220693044292887504460294270570566192625915347773069869766967035575478854286209783252688899572116 : Int) * (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) = (9135246500899869364690669920542680318089459242747893244017958266214968618701546785278869703852035762823430707600192023135043732 : Int) * 301536048321 * 341786637738004719591180519117201728038499855043538637363126261752989666865145299304662066594413737031568458020816055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0) = N3.frac (9135246500899869364690669920542680318089459242747893244017958266214968618701546785278869703852035762823430707600192023135043732) (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (9135246500899869364690669920542680318089459242747893244017958266214968618701546785278869703852035762823430707600192023135043732 : Int) * (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) = (18270493001799738729381339841085360636178918485495786488035916532429937237403093570557739407704071525646861415200384046270087464 : Int) * 1 * 103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) = N3.frac (18270493001799738729381339841085360636178918485495786488035916532429937237403093570557739407704071525646861415200384046270087464) (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (170376662820758961489552607392293056963891339978728130143180345575468280761584122224313298078647975251464890371659044266657836096247936428065478823361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26658141377 : Int) * (128812616547658821194934830132371723079735692022846590627517914219113502514303646975034948534977724531997754653663853211326721 : Int) * (170376662820758961489552607392293056963891339978728130143180345575468280761584122224313298078647975251464890371659044266657836096247936428065478823361 : Int) = (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * 301536048321 * 565029169047757096774122937791502772274905420523663194508287978020816402743668169795724773756470811329455906163841805037070117332533418241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) = N3.frac (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817) (170376662820758961489552607392293056963891339978728130143180345575468280761584122224313298078647975251464890371659044266657836096247936428065478823361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (301536048321 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (26658141377 : Int) * (26658141377 : Int) * (90923988437044446919041 : Int) = (710656501676119456129 : Int) * 301536048321 * 301536048321 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) = N3.frac (710656501676119456129) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082F04LogY ^ 2) = (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogY) := pow_two q11EdgeS005G000082F04LogY
  have hBridge38 : (q11EdgeS005G000082F04LogY ^ 2) = N3.frac (710656501676119456129) (90923988437044446919041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 90923988437044446919041 - (710656501676119456129 : Int) * 1) * (90923988437044446919041 : Int) = (90213331935368327462912 : Int) * 1 * 90923988437044446919041 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2)) = N3.frac (90213331935368327462912) (90923988437044446919041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (170376662820758961489552607392293056963891339978728130143180345575468280761584122224313298078647975251464890371659044266657836096247936428065478823361 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90923988437044446919041 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (169045008927779032021489639464276843977495583135717615791991593387952819110952213950238974988562020685820296216247149617461751180821466770827905073152 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (90213331935368327462912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * 90923988437044446919041 * (169045008927779032021489639464276843977495583135717615791991593387952819110952213950238974988562020685820296216247149617461751180821466770827905073152 : Int) = (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * 170376662820758961489552607392293056963891339978728130143180345575468280761584122224313298078647975251464890371659044266657836096247936428065478823361 * (90213331935368327462912 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))) = N3.frac (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817) (169045008927779032021489639464276843977495583135717615791991593387952819110952213950238974988562020685820296216247149617461751180821466770827905073152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (169045008927779032021489639464276843977495583135717615791991593387952819110952213950238974988562020685820296216247149617461751180821466770827905073152 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * (84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 : Int) = (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * 1 * 169045008927779032021489639464276843977495583135717615791991593387952819110952213950238974988562020685820296216247149617461751180821466770827905073152 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2)))) = N3.frac (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817) (84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G000082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G000082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G000082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1312776758793 : Int) * 137438953472 - (164097094849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082F04LogUp - q11EdgeS005G000082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1312776758792 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (164097094849 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1312776758792 : Int) = (1 : Int) * 1099511627776 * (164097094849 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082F04LogUp - q11EdgeS005G000082F04LogDown) / q11EdgeS005G000082F04LogDown) = N3.frac (1) (1312776758792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1549579248504641126863655028422537736460376178744078144759922939389567508517061961210523937395151856286686048648932204826732719157530112065922463170560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((18270493001799738729381339841085360636178918485495786488035916532429937237403093570557739407704071525646861415200384046270087464 : Int) * 84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 - (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * 103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655) * (1549579248504641126863655028422537736460376178744078144759922939389567508517061961210523937395151856286686048648932204826732719157530112065922463170560 : Int) = (274707008298967696196620121909742659025039508762147961523590597923616341696660138589336301547051163734296017936539502801156631660911905236975719050883 : Int) * 103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 * 84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) = N3.frac (274707008298967696196620121909742659025039508762147961523590597923616341696660138589336301547051163734296017936539502801156631660911905236975719050883) (1549579248504641126863655028422537736460376178744078144759922939389567508517061961210523937395151856286686048648932204826732719157530112065922463170560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1549579248504641126863655028422537736460376178744078144759922939389567508517061961210523937395151856286686048648932204826732719157530112065922463170560 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (29555878610699484383843517845583681801993869376069605727385004794875478906956900810442427394774472356542321179369587036642698653364755860632371200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((274707008298967696196620121909742659025039508762147961523590597923616341696660138589336301547051163734296017936539502801156631660911905236975719050883 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1549579248504641126863655028422537736460376178744078144759922939389567508517061961210523937395151856286686048648932204826732719157530112065922463170560) * (29555878610699484383843517845583681801993869376069605727385004794875478906956900810442427394774472356542321179369587036642698653364755860632371200000000000000000000 : Int) = (107672490006922186375330196587377860826273599056885475331474248625176932884705259673557983067621609268680033962040749026806541201431009988097594778227974106060982327 : Int) * 1549579248504641126863655028422537736460376178744078144759922939389567508517061961210523937395151856286686048648932204826732719157530112065922463170560 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogK : Rat) * L2.lo)) = N3.frac (107672490006922186375330196587377860826273599056885475331474248625176932884705259673557983067621609268680033962040749026806541201431009988097594778227974106060982327) (29555878610699484383843517845583681801993869376069605727385004794875478906956900810442427394774472356542321179369587036642698653364755860632371200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((18270493001799738729381339841085360636178918485495786488035916532429937237403093570557739407704071525646861415200384046270087464 : Int) * 84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 + (3433904943068778513775736777970245018176687921737975526930815703853286305635951585767180047561355210119757303803930669942123186155834817 : Int) * 103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655) * (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 : Int) = (824121024897280818133597931365743308120695253238443320242162971078811414817404277261628859315587881008119802882731681706888327356429349261404298982519 : Int) * 103060992112439113264772264377958404528121792838759962114758136487573586354062145561816588613188860518217213660184249984332593655 * 84522504463889516010744819732138421988747791567858807895995796693976409555476106975119487494281010342910148108123574808730875590410733385413952536576 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) = N3.frac (824121024897280818133597931365743308120695253238443320242162971078811414817404277261628859315587881008119802882731681706888327356429349261404298982519) (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1312776758792 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((824121024897280818133597931365743308120695253238443320242162971078811414817404277261628859315587881008119802882731681706888327356429349261404298982519 : Int) * 1312776758792 + (1 : Int) * 4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680) * (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 : Int) = (824121024900821966858527850935850801435824830284016291542541859386628096378716540171901889651104631363671260084309670066046213844565325278484955837559 : Int) * 4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 * 1312776758792 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogUp - q11EdgeS005G000082F04LogDown) / q11EdgeS005G000082F04LogDown)) = N3.frac (824121024900821966858527850935850801435824830284016291542541859386628096378716540171901889651104631363671260084309670066046213844565325278484955837559) (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (88667635832098453151530553536751045405981608128208817182155014384626436720870702431327282184323417069626963538108761109928095960094267581897113600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((824121024900821966858527850935850801435824830284016291542541859386628096378716540171901889651104631363671260084309670066046213844565325278484955837559 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680) * (88667635832098453151530553536751045405981608128208817182155014384626436720870702431327282184323417069626963538108761109928095960094267581897113600000000000000000000 : Int) = (323017470020841305797512943390944320875725954821106378559018458695525539015522772285725533401582079957127692396216287750945681984259071388852545181246745645838526299 : Int) * 4648737745513923380590965085267613209381128536232234434279768818168702525551185883631571812185455568860058145946796614480198157472590336197767389511680 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogUp - q11EdgeS005G000082F04LogDown) / q11EdgeS005G000082F04LogDown)) + ((q11EdgeS005G000082F04LogK : Rat) * L2.hi)) = N3.frac (323017470020841305797512943390944320875725954821106378559018458695525539015522772285725533401582079957127692396216287750945681984259071388852545181246745645838526299) (88667635832098453151530553536751045405981608128208817182155014384626436720870702431327282184323417069626963538108761109928095960094267581897113600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29555878610699484383843517845583681801993869376069605727385004794875478906956900810442427394774472356542321179369587036642698653364755860632371200000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (4005536641747 : Int) * 29555878610699484383843517845583681801993869376069605727385004794875478906956900810442427394774472356542321179369587036642698653364755860632371200000000000000000000 ≤ (107672490006922186375330196587377860826273599056885475331474248625176932884705259673557983067621609268680033962040749026806541201431009988097594778227974106060982327 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (107672490006922186375330196587377860826273599056885475331474248625176932884705259673557983067621609268680033962040749026806541201431009988097594778227974106060982327 : Int) * 1099511627776 < ((4005536641747 : Int)+1) * 29555878610699484383843517845583681801993869376069605727385004794875478906956900810442427394774472356542321179369587036642698653364755860632371200000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogK : Rat) * L2.lo))) = N3.frac (4005536641747) 1099511627776 := root129_rdn_cert (4005536641747 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (88667635832098453151530553536751045405981608128208817182155014384626436720870702431327282184323417069626963538108761109928095960094267581897113600000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((4005536641749 : Int)-1) * 88667635832098453151530553536751045405981608128208817182155014384626436720870702431327282184323417069626963538108761109928095960094267581897113600000000000000000000 < (323017470020841305797512943390944320875725954821106378559018458695525539015522772285725533401582079957127692396216287750945681984259071388852545181246745645838526299 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (323017470020841305797512943390944320875725954821106378559018458695525539015522772285725533401582079957127692396216287750945681984259071388852545181246745645838526299 : Int) * 1099511627776 ≤ (4005536641749 : Int) * 88667635832098453151530553536751045405981608128208817182155014384626436720870702431327282184323417069626963538108761109928095960094267581897113600000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogUp - q11EdgeS005G000082F04LogDown) / q11EdgeS005G000082F04LogDown)) + ((q11EdgeS005G000082F04LogK : Rat) * L2.hi))) = N3.frac (4005536641749) 1099511627776 := root129_rup_cert (4005536641749 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082F04LogPositive.lo = N3.frac (4005536641747) (1099511627776) := by simp only [q11EdgeS005G000082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082F04LogPositive.hi = N3.frac (4005536641749) (1099511627776) := by simp only [q11EdgeS005G000082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (4005536641747 : Int) * 1099511627776 = (4005536641747 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogK : Rat) * L2.lo))) = q11EdgeS005G000082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (4005536641749 : Int) * 1099511627776 = (4005536641749 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F04LogY * q11EdgeS005G000082F04LogP6) / ((1 : Rat) - (q11EdgeS005G000082F04LogY ^ 2))))) + ((q11EdgeS005G000082F04LogUp - q11EdgeS005G000082F04LogDown) / q11EdgeS005G000082F04LogDown)) + ((q11EdgeS005G000082F04LogK : Rat) * L2.hi))) = q11EdgeS005G000082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082F04LogValue : QI := ⟨((4005536641747 : Rat) / 1099511627776), ((4005536641749 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082F04LogValue_exact : logI q11EdgeS005G000082F04LogArgument = q11EdgeS005G000082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082F04LogArgument q11EdgeS005G000082F04LogK q11EdgeS005G000082F04LogPositive q11EdgeS005G000082F04LogValue q11EdgeS005G000082F04LogK_exact q11EdgeS005G000082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F04LogArgument = N3.frac (8070311330475686973544457800840632584408521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (8070311330475686973544457800840632584408521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F04LogPositive.lo = N3.frac (4005536641747) (1099511627776) := by simp only [q11EdgeS005G000082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082F04LogPositive.hi = N3.frac (4005536641749) (1099511627776) := by simp only [q11EdgeS005G000082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082F04LogValue.lo = N3.frac (4005536641747) (1099511627776) := by simp only [q11EdgeS005G000082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082F04LogValue.hi = N3.frac (4005536641749) (1099511627776) := by simp only [q11EdgeS005G000082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4005536641747 : Int) * 1099511627776 = (4005536641747 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F04LogPositive.lo = q11EdgeS005G000082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4005536641749 : Int) * 1099511627776 = (4005536641749 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082F04LogPositive.hi = q11EdgeS005G000082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082F04AtanMagnitude : Rat := ((2798080763351773818461 : Rat) / 490973901787500000000)
def q11EdgeS005G000082F04AtanReduced : Rat := ((490973901787500000000 : Rat) / 2798080763351773818461)
def q11EdgeS005G000082F04AtanRatio : Rat := ((-834185156201773818461 : Rat) / 11683296955194595273844)
def q11EdgeS005G000082F04AtanDown : Rat := ((-2453278713 : Rat) / 34359738368)
def q11EdgeS005G000082F04AtanUp : Rat := ((-78504918815 : Rat) / 1099511627776)
def q11EdgeS005G000082F04AtanIndex : Nat := 1
theorem q11EdgeS005G000082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082F04AtanArgument = q11EdgeS005G000082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082F04AtanArgument = N3.frac (2798080763351773818461) (490973901787500000000) := by simp only [q11EdgeS005G000082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (2798080763351773818461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082F04AtanMagnitude = N3.frac (2798080763351773818461) (490973901787500000000) := by simp only [q11EdgeS005G000082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2798080763351773818461 : Int) * 490973901787500000000 = (2798080763351773818461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F04AtanArgument = q11EdgeS005G000082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082F04AtanMagnitude = q11EdgeS005G000082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G000082F04AtanMagnitude = N3.frac (2798080763351773818461) (490973901787500000000) := by simp only [q11EdgeS005G000082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 490973901787500000000 < (2798080763351773818461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 490973901787500000000 * (2798080763351773818461 : Int) = (490973901787500000000 : Int) * 1 * (2798080763351773818461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082F04AtanMagnitude) = N3.frac (490973901787500000000) (2798080763351773818461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082F04AtanReduced = N3.frac (490973901787500000000) (2798080763351773818461) := by simp only [q11EdgeS005G000082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (490973901787500000000 : Int) * 2798080763351773818461 = (490973901787500000000 : Int) * 2798080763351773818461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082F04AtanMagnitude) = q11EdgeS005G000082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082F04AtanIndex_exact : atIdx q11EdgeS005G000082F04AtanReduced = q11EdgeS005G000082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G000082F04AtanReduced = N3.frac (490973901787500000000) (2798080763351773818461) := by simp only [q11EdgeS005G000082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2798080763351773818461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2798080763351773818461 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2798080763351773818461 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (490973901787500000000 : Int) * 8 < (3 : Int) * 2798080763351773818461 := by decide +kernel
  have hBridge25 : q11EdgeS005G000082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G000082F04AtanIndex]
theorem q11EdgeS005G000082F04AtanRatio_exact : (q11EdgeS005G000082F04AtanReduced - (q11EdgeS005G000082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082F04AtanReduced * ((q11EdgeS005G000082F04AtanIndex : Rat) / 4)) = q11EdgeS005G000082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G000082F04AtanReduced = N3.frac (490973901787500000000) (2798080763351773818461) := by simp only [q11EdgeS005G000082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G000082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G000082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11192323053407095273844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((490973901787500000000 : Int) * 4 - (1 : Int) * 2798080763351773818461) * (11192323053407095273844 : Int) = (-834185156201773818461 : Int) * 2798080763351773818461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082F04AtanReduced - ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-834185156201773818461) (11192323053407095273844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (490973901787500000000 : Int) * (1 : Int) * (2798080763351773818461 : Int) = (122743475446875000000 : Int) * 2798080763351773818461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F04AtanReduced * ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (122743475446875000000) (2798080763351773818461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2798080763351773818461 + (122743475446875000000 : Int) * 1) * (2798080763351773818461 : Int) = (2920824238798648818461 : Int) * 1 * 2798080763351773818461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082F04AtanReduced * ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2920824238798648818461) (2798080763351773818461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11192323053407095273844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2798080763351773818461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11683296955194595273844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2920824238798648818461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-834185156201773818461 : Int) * 2798080763351773818461 * (11683296955194595273844 : Int) = (-834185156201773818461 : Int) * 11192323053407095273844 * (2920824238798648818461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082F04AtanReduced - ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F04AtanReduced * ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-834185156201773818461) (11683296955194595273844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082F04AtanRatio = N3.frac (-834185156201773818461) (11683296955194595273844) := by simp only [q11EdgeS005G000082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11683296955194595273844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11683296955194595273844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-834185156201773818461 : Int) * 11683296955194595273844 = (-834185156201773818461 : Int) * 11683296955194595273844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082F04AtanReduced - ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F04AtanReduced * ((q11EdgeS005G000082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082F04AtanDown_exact : rdn q11EdgeS005G000082F04AtanRatio = q11EdgeS005G000082F04AtanDown := by
  have hBridge1 : q11EdgeS005G000082F04AtanRatio = N3.frac (-834185156201773818461) (11683296955194595273844) := by simp only [q11EdgeS005G000082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11683296955194595273844 : Nat) := by decide +kernel
  have hInt3 : (-78504918816 : Int) * 11683296955194595273844 ≤ (-834185156201773818461 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-834185156201773818461 : Int) * 1099511627776 < ((-78504918816 : Int)+1) * 11683296955194595273844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082F04AtanRatio) = N3.frac (-78504918816) 1099511627776 := root129_rdn_cert (-78504918816 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78504918816 : Int) * 34359738368 = (-2453278713 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082F04AtanRatio) = q11EdgeS005G000082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082F04AtanUp_exact : rup q11EdgeS005G000082F04AtanRatio = q11EdgeS005G000082F04AtanUp := by
  have hBridge1 : q11EdgeS005G000082F04AtanRatio = N3.frac (-834185156201773818461) (11683296955194595273844) := by simp only [q11EdgeS005G000082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11683296955194595273844 : Nat) := by decide +kernel
  have hInt3 : ((-78504918815 : Int)-1) * 11683296955194595273844 < (-834185156201773818461 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-834185156201773818461 : Int) * 1099511627776 ≤ (-78504918815 : Int) * 11683296955194595273844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082F04AtanRatio) = N3.frac (-78504918815) 1099511627776 := root129_rup_cert (-78504918815 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F04AtanUp = N3.frac (-78504918815) (1099511627776) := by simp only [q11EdgeS005G000082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78504918815 : Int) * 1099511627776 = (-78504918815 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082F04AtanRatio) = q11EdgeS005G000082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082F04AtanH0 : Rat := ((881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013 : Rat) / (385 * 2 ^ 350))
def q11EdgeS005G000082F04AtanH1 : Rat := ((745648090673227468615539097318042872098724495952375949474530788693874765838032584881449 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS005G000082F04AtanH2 : Rat := ((126244295752018072075095963048553898210068823165384700738215414573 : Rat) / (385 * 2 ^ 210))
def q11EdgeS005G000082F04AtanH3 : Rat := ((15271224550083506999849053329229520591389095 : Rat) / (77 * 2 ^ 140))
def q11EdgeS005G000082F04AtanH4 : Rat := ((12932340639898593910343 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G000082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F04AtanP1 : Rat := ((6018576443658936369 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G000082F04AtanP2 : Rat := ((36223262408166250065232908072390904161 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G000082F04AtanP3 : Rat := ((218012473842265668474829258599207020055397330859476331409 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G000082F04AtanP4 : Rat := ((1312124739490870197940585132570504308941966430590534887583103381247087113921 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G000082F04AtanP5 : Rat := ((7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G000082F04AtanP6 : Rat := ((47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G000082F04AtanH6_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 6 0 = q11EdgeS005G000082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082F04AtanH5_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 5 1 = q11EdgeS005G000082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6018576443658936369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH6)) = q11EdgeS005G000082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F04AtanDown ^ 2) 5 0 q11EdgeS005G000082F04AtanH6 q11EdgeS005G000082F04AtanH5 q11EdgeS005G000082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57e7369ee10082b7 : q11EdgeS005G000082F04AtanH4 = N3.frac (12932340639898593910343) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanH4_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 4 2 = q11EdgeS005G000082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH4 = N3.frac (12932340639898593910343) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_57e7369ee10082b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6018576443658936369 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-6018576443658936369 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH5) = N3.frac (-6018576443658936369) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-6018576443658936369 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12932340639898593910343 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH5)) = N3.frac (12932340639898593910343) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12932340639898593910343 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12932340639898593910343 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH5)) = q11EdgeS005G000082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F04AtanDown ^ 2) 4 1 q11EdgeS005G000082F04AtanH5 q11EdgeS005G000082F04AtanH4 q11EdgeS005G000082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_309f2930bcf7e6e2 : q11EdgeS005G000082F04AtanH3 = N3.frac (15271224550083506999849053329229520591389095) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanH3_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 3 3 = q11EdgeS005G000082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH3 = N3.frac (15271224550083506999849053329229520591389095) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_309f2930bcf7e6e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F04AtanH4 = N3.frac (12932340639898593910343) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_57e7369ee10082b7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6018576443658936369 : Int) * (12932340639898593910343 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-8648253415185201422393283316603991996063 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH4) = N3.frac (-8648253415185201422393283316603991996063) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-8648253415185201422393283316603991996063 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15271224550083506999849053329229520591389095 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH4)) = N3.frac (15271224550083506999849053329229520591389095) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15271224550083506999849053329229520591389095 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15271224550083506999849053329229520591389095 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH4)) = q11EdgeS005G000082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F04AtanDown ^ 2) 3 2 q11EdgeS005G000082F04AtanH4 q11EdgeS005G000082F04AtanH3 q11EdgeS005G000082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75b2b5e70ceb86fc : q11EdgeS005G000082F04AtanH2 = N3.frac (126244295752018072075095963048553898210068823165384700738215414573) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanH2_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 2 4 = q11EdgeS005G000082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH2 = N3.frac (126244295752018072075095963048553898210068823165384700738215414573) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_75b2b5e70ceb86fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F04AtanH3 = N3.frac (15271224550083506999849053329229520591389095) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_309f2930bcf7e6e2
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6018576443658936369 : Int) * (15271224550083506999849053329229520591389095 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-91911032342958634167332801672418134720367697680189747925496055 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH3) = N3.frac (-91911032342958634167332801672418134720367697680189747925496055) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-91911032342958634167332801672418134720367697680189747925496055 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126244295752018072075095963048553898210068823165384700738215414573 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH3)) = N3.frac (126244295752018072075095963048553898210068823165384700738215414573) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126244295752018072075095963048553898210068823165384700738215414573 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126244295752018072075095963048553898210068823165384700738215414573 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH3)) = q11EdgeS005G000082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F04AtanDown ^ 2) 2 3 q11EdgeS005G000082F04AtanH3 q11EdgeS005G000082F04AtanH2 q11EdgeS005G000082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edeead23ff48c2df : q11EdgeS005G000082F04AtanH1 = N3.frac (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanH1_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 1 5 = q11EdgeS005G000082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH1 = N3.frac (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_edeead23ff48c2df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F04AtanH2 = N3.frac (126244295752018072075095963048553898210068823165384700738215414573) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_75b2b5e70ceb86fc
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6018576443658936369 : Int) * (126244295752018072075095963048553898210068823165384700738215414573 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-759810944559407896151245603003968986200712360899255402472329685201127988657562305437 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH2) = N3.frac (-759810944559407896151245603003968986200712360899255402472329685201127988657562305437) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-759810944559407896151245603003968986200712360899255402472329685201127988657562305437 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH2)) = N3.frac (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH2)) = q11EdgeS005G000082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F04AtanDown ^ 2) 1 4 q11EdgeS005G000082F04AtanH2 q11EdgeS005G000082F04AtanH1 q11EdgeS005G000082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e02160d47f816dec : q11EdgeS005G000082F04AtanH0 = N3.frac (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanH0_exact : hsum (-q11EdgeS005G000082F04AtanDown ^ 2) 0 6 = q11EdgeS005G000082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge8 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (-6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F04AtanH0 = N3.frac (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_e02160d47f816dec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F04AtanH1 = N3.frac (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_edeead23ff48c2df
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6018576443658936369 : Int) * (745648090673227468615539097318042872098724495952375949474530788693874765838032584881449 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-1495913344595049832936668236181480699547244676671027889427127679460280059981857386525308444230457766506227 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH1) = N3.frac (-1495913344595049832936668236181480699547244676671027889427127679460280059981857386525308444230457766506227) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-1495913344595049832936668236181480699547244676671027889427127679460280059981857386525308444230457766506227 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH1)) = N3.frac (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F04AtanDown ^ 2)) * q11EdgeS005G000082F04AtanH1)) = q11EdgeS005G000082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F04AtanDown ^ 2) 0 5 q11EdgeS005G000082F04AtanH1 q11EdgeS005G000082F04AtanH0 q11EdgeS005G000082F04AtanH1_exact hBridge33
theorem q11EdgeS005G000082F04AtanP0_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f23a6f12acabe72c : q11EdgeS005G000082F04AtanP1 = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanP1_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP1 = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_f23a6f12acabe72c
  have hBridge2 : q11EdgeS005G000082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge10 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6018576443658936369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F04AtanP0 * (q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6018576443658936369 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (6018576443658936369 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F04AtanP0 * (q11EdgeS005G000082F04AtanDown ^ 2)) = q11EdgeS005G000082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04AtanDown ^ 2) 0 q11EdgeS005G000082F04AtanP0 q11EdgeS005G000082F04AtanP1 q11EdgeS005G000082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_577dac16eaf0506e : q11EdgeS005G000082F04AtanP2 = N3.frac (36223262408166250065232908072390904161) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanP2_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP2 = N3.frac (36223262408166250065232908072390904161) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_577dac16eaf0506e
  have hBridge2 : q11EdgeS005G000082F04AtanP1 = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_f23a6f12acabe72c
  have hBridge3 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge10 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6018576443658936369 : Int) * (6018576443658936369 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (36223262408166250065232908072390904161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F04AtanP1 * (q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (36223262408166250065232908072390904161) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36223262408166250065232908072390904161 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (36223262408166250065232908072390904161 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F04AtanP1 * (q11EdgeS005G000082F04AtanDown ^ 2)) = q11EdgeS005G000082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04AtanDown ^ 2) 1 q11EdgeS005G000082F04AtanP1 q11EdgeS005G000082F04AtanP2 q11EdgeS005G000082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a86d8fe2812a2520 : q11EdgeS005G000082F04AtanP3 = N3.frac (218012473842265668474829258599207020055397330859476331409) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanP3_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP3 = N3.frac (218012473842265668474829258599207020055397330859476331409) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a86d8fe2812a2520
  have hBridge2 : q11EdgeS005G000082F04AtanP2 = N3.frac (36223262408166250065232908072390904161) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_577dac16eaf0506e
  have hBridge3 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge10 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36223262408166250065232908072390904161 : Int) * (6018576443658936369 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (218012473842265668474829258599207020055397330859476331409 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F04AtanP2 * (q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (218012473842265668474829258599207020055397330859476331409) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218012473842265668474829258599207020055397330859476331409 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (218012473842265668474829258599207020055397330859476331409 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F04AtanP2 * (q11EdgeS005G000082F04AtanDown ^ 2)) = q11EdgeS005G000082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04AtanDown ^ 2) 2 q11EdgeS005G000082F04AtanP2 q11EdgeS005G000082F04AtanP3 q11EdgeS005G000082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_88121489b6d23254 : q11EdgeS005G000082F04AtanP4 = N3.frac (1312124739490870197940585132570504308941966430590534887583103381247087113921) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanP4_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP4 = N3.frac (1312124739490870197940585132570504308941966430590534887583103381247087113921) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_88121489b6d23254
  have hBridge2 : q11EdgeS005G000082F04AtanP3 = N3.frac (218012473842265668474829258599207020055397330859476331409) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a86d8fe2812a2520
  have hBridge3 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge10 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218012473842265668474829258599207020055397330859476331409 : Int) * (6018576443658936369 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (1312124739490870197940585132570504308941966430590534887583103381247087113921 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F04AtanP3 * (q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (1312124739490870197940585132570504308941966430590534887583103381247087113921) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1312124739490870197940585132570504308941966430590534887583103381247087113921 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (1312124739490870197940585132570504308941966430590534887583103381247087113921 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F04AtanP3 * (q11EdgeS005G000082F04AtanDown ^ 2)) = q11EdgeS005G000082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04AtanDown ^ 2) 3 q11EdgeS005G000082F04AtanP3 q11EdgeS005G000082F04AtanP4 q11EdgeS005G000082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29a03ef75c11fa68 : q11EdgeS005G000082F04AtanP5 = N3.frac (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanP5_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP5 = N3.frac (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_29a03ef75c11fa68
  have hBridge2 : q11EdgeS005G000082F04AtanP4 = N3.frac (1312124739490870197940585132570504308941966430590534887583103381247087113921) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_88121489b6d23254
  have hBridge3 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge10 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1312124739490870197940585132570504308941966430590534887583103381247087113921 : Int) * (6018576443658936369 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F04AtanP4 * (q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F04AtanP4 * (q11EdgeS005G000082F04AtanDown ^ 2)) = q11EdgeS005G000082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04AtanDown ^ 2) 4 q11EdgeS005G000082F04AtanP4 q11EdgeS005G000082F04AtanP5 q11EdgeS005G000082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3dfa30addc6eace : q11EdgeS005G000082F04AtanP6 = N3.frac (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanP6_exact : (q11EdgeS005G000082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G000082F04AtanP6 = N3.frac (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a3dfa30addc6eace
  have hBridge2 : q11EdgeS005G000082F04AtanP5 = N3.frac (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_29a03ef75c11fa68
  have hBridge3 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2453278713 : Int) * (-2453278713 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6018576443658936369 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F04AtanDown ^ 2) = (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanDown) := pow_two q11EdgeS005G000082F04AtanDown
  have hBridge10 : (q11EdgeS005G000082F04AtanDown ^ 2) = N3.frac (6018576443658936369) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7897123048241869898411137709406149715419505159082061444670536799799199794004366237676793092849 : Int) * (6018576443658936369 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F04AtanP5 * (q11EdgeS005G000082F04AtanDown ^ 2)) = N3.frac (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F04AtanP5 * (q11EdgeS005G000082F04AtanDown ^ 2)) = q11EdgeS005G000082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F04AtanDown ^ 2) 5 q11EdgeS005G000082F04AtanP5 q11EdgeS005G000082F04AtanP6 q11EdgeS005G000082F04AtanP5_exact hBridge19
def q11EdgeS005G000082F04AtanSeries : QI := ⟨((-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633 : Rat) / (5005 * 2 ^ 455)), ((-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS005G000082F04AtanShifted : QI := ⟨((7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023 : Rat) / (477313995361328125 * 2 ^ 455)), ((7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G000082F04AtanPositive : QI := ⟨((62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679 : Rat) / (477313995361328125 * 2 ^ 455)), ((62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G000082F04AtanValue : QI := ⟨((96007741165 : Rat) / 68719476736), ((768061929321 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e0a084ccf3e64069 : q11EdgeS005G000082F04AtanSeries.lo = N3.frac (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55274548431ac8ae : q11EdgeS005G000082F04AtanSeries.hi = N3.frac (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanSeries_exact : atser q11EdgeS005G000082F04AtanRatio = q11EdgeS005G000082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082F04AtanRatio q11EdgeS005G000082F04AtanDown q11EdgeS005G000082F04AtanUp q11EdgeS005G000082F04AtanH0 q11EdgeS005G000082F04AtanP6 q11EdgeS005G000082F04AtanSeries
    q11EdgeS005G000082F04AtanDown_exact q11EdgeS005G000082F04AtanUp_exact q11EdgeS005G000082F04AtanH0_exact q11EdgeS005G000082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F04AtanDown = N3.frac (-2453278713) (34359738368) := by simp only [q11EdgeS005G000082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F04AtanUp = N3.frac (-78504918815) (1099511627776) := by simp only [q11EdgeS005G000082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F04AtanH0 = N3.frac (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_e02160d47f816dec
  have hBridge7 : q11EdgeS005G000082F04AtanP6 = N3.frac (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a3dfa30addc6eace
  have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2453278713 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2453278713 : Int) * (881501053811582482137229376455121991507130276153117204749544575484505027234084793720431834503167931557024013 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (-2162567770803022816270967574055614181582609494204253967006120203480757844654865492471331492754160817553087956722735269 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanH0) = N3.frac (-2162567770803022816270967574055614181582609494204253967006120203480757844654865492471331492754160817553087956722735269) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G000082F04AtanDown) = N3.frac (2453278713) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2453278713) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2453278713 : Int) * (47529438750824572323802786131290266147950053052917174556074941620822168930585695918592871015207040192273199925281 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) = N3.frac (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) / (13 : Rat)) = N3.frac (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2162567770803022816270967574055614181582609494204253967006120203480757844654865492471331492754160817553087956722735269 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanH0) - (((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) / (13 : Rat))) = N3.frac (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2162567770803022816270967574055614181582609494204253967006120203480757844654865492471331492754160817553087956722735269 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (116602960328235234479314318425986033164870373741942366890523879111080744595895862419374871375162130991439268457085067843353 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-33190422062766494727647124170460122773619444787409487549083001122455739222877447769701161774636805905240387279727673044191106527450088702823 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanH0) + (((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) / (13 : Rat))) = N3.frac (-33190422062766494727647124170460122773619444787409487549083001122455739222877447769701161774636805905240387279727673044191106527450088702823) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-78504918815 : Int) * 34359738368 - (-2453278713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge44 : (q11EdgeS005G000082F04AtanUp - q11EdgeS005G000082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-33190422062766494727647124170460122773619444787409487549083001122455739222877447769701161774636805905240387279727673044191106527450088702823 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanH0) + (((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F04AtanUp - q11EdgeS005G000082F04AtanDown)) = N3.frac (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G000082F04AtanSeries.lo = N3.frac (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e0a084ccf3e64069
  have hBridge53 : q11EdgeS005G000082F04AtanSeries.hi = N3.frac (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_55274548431ac8ae
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanH0) - (((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) / (13 : Rat))) = q11EdgeS005G000082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G000082F04AtanDown * q11EdgeS005G000082F04AtanH0) + (((-q11EdgeS005G000082F04AtanDown) * q11EdgeS005G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F04AtanUp - q11EdgeS005G000082F04AtanDown)) = q11EdgeS005G000082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ac468cc03ba6b281 : q11EdgeS005G000082F04AtanShifted.lo = N3.frac (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2078686fa1cfeae : q11EdgeS005G000082F04AtanShifted.hi = N3.frac (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanShifted_exact : atanS q11EdgeS005G000082F04AtanReduced = q11EdgeS005G000082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082F04AtanReduced q11EdgeS005G000082F04AtanRatio q11EdgeS005G000082F04AtanIndex q11EdgeS005G000082F04AtanSeries q11EdgeS005G000082F04AtanShifted
    q11EdgeS005G000082F04AtanIndex_exact q11EdgeS005G000082F04AtanRatio_exact q11EdgeS005G000082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F04AtanSeries.lo = N3.frac (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e0a084ccf3e64069
  have hBridge9 : q11EdgeS005G000082F04AtanSeries.hi = N3.frac (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_55274548431ac8ae
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-33190422062766584511926576911590671845644632796655024499270782418078244926264363301874500614450868823891346154568536452427818482952328084633 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G000082F04AtanSeries.lo) = N3.frac (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-33190422062342995831801339308027567750681330348453818372988764002133221818672852443603531274047356689464288079642912210119395563186050138983 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G000082F04AtanSeries.hi) = N3.frac (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082F04AtanShifted.lo = N3.frac (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac468cc03ba6b281
  have hBridge21 : q11EdgeS005G000082F04AtanShifted.hi = N3.frac (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f2078686fa1cfeae
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G000082F04AtanSeries.lo) = q11EdgeS005G000082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G000082F04AtanSeries.hi) = q11EdgeS005G000082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2dfcde0d4ed37c03 : q11EdgeS005G000082F04AtanPositive.lo = N3.frac (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27c61c953931724f : q11EdgeS005G000082F04AtanPositive.hi = N3.frac (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F04AtanPositive_exact : atanP q11EdgeS005G000082F04AtanMagnitude = q11EdgeS005G000082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082F04AtanMagnitude q11EdgeS005G000082F04AtanReduced q11EdgeS005G000082F04AtanShifted q11EdgeS005G000082F04AtanPositive
    q11EdgeS005G000082F04AtanReduced_exact q11EdgeS005G000082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F04AtanMagnitude = N3.frac (2798080763351773818461) (490973901787500000000) := by simp only [q11EdgeS005G000082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 490973901787500000000 < (2798080763351773818461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082F04AtanShifted.lo = N3.frac (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac468cc03ba6b281
  have hBridge24 : q11EdgeS005G000082F04AtanShifted.hi = N3.frac (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f2078686fa1cfeae
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (7713501250814759215371183684652667689970999805845118203902651478840219114361138270883943184009742421763279407091240228517001238627450277349554008668749641 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F04AtanShifted.hi) = N3.frac (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (7713501250774362650786783362288949724684140288101821716470300173968996619103858052694976542824225432472427800304116050241881769609472117052858374363300023 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F04AtanShifted.lo) = N3.frac (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082F04AtanPositive.lo = N3.frac (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2dfcde0d4ed37c03
  have hBridge46 : q11EdgeS005G000082F04AtanPositive.hi = N3.frac (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_27c61c953931724f
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F04AtanShifted.hi) = q11EdgeS005G000082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F04AtanShifted.lo) = q11EdgeS005G000082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082F04AtanValue_exact : atanI q11EdgeS005G000082F04AtanArgument = q11EdgeS005G000082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082F04AtanArgument q11EdgeS005G000082F04AtanMagnitude q11EdgeS005G000082F04AtanPositive q11EdgeS005G000082F04AtanValue
    q11EdgeS005G000082F04AtanMagnitude_exact q11EdgeS005G000082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F04AtanArgument = N3.frac (2798080763351773818461) (490973901787500000000) := by simp only [q11EdgeS005G000082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (2798080763351773818461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F04AtanPositive.lo = N3.frac (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2dfcde0d4ed37c03
  have hBridge10 : q11EdgeS005G000082F04AtanPositive.hi = N3.frac (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_27c61c953931724f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1536123858640 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9363596938229711546502800099753278609896327714889719195204342048878812704680449235240626213576100720281859694583877748316368725572070654127209280809467904 rfl
  have hInt13 : (62040973474168377635792703375479841585007772799307338747305316259036107782637474152443254123797048389399989234681863870616971398910193911734788189873258679 : Int) * 1099511627776 < ((1536123858640 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35043480882809259244505081473482349984341648484329359072726058914244962161134450743367603874587798762525957940173961858096481386137113345872790719190532095 rfl
  have hBridge14 : (rdn q11EdgeS005G000082F04AtanPositive.lo) = N3.frac (1536123858640) 1099511627776 := root129_rdn_cert (1536123858640 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1536123858642 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9373011844073544233375924432211192013797335278844189954905996937188159562583602932272986677670024537387182390057401955583238156221138616389287642390331391 rfl
  have hInt17 : (62040973474208774200599139086948754404249671724916813377708857444903425669234406375447839639311639878583881991909807546306129956101961270063548074737254217 : Int) * 1099511627776 ≤ (1536123858642 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35034065976965426557631957141024436580440640920374888313024404025935615303231297046335243410493874945420635244700437650829611955488045383610712357609668608 rfl
  have hBridge18 : (rup q11EdgeS005G000082F04AtanPositive.hi) = N3.frac (1536123858642) 1099511627776 := root129_rup_cert (1536123858642 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082F04AtanValue.lo = N3.frac (96007741165) (68719476736) := by simp only [q11EdgeS005G000082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082F04AtanValue.hi = N3.frac (768061929321) (549755813888) := by simp only [q11EdgeS005G000082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1536123858640 : Int) * 68719476736 = (96007741165 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082F04AtanPositive.lo) = q11EdgeS005G000082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1536123858642 : Int) * 549755813888 = (768061929321 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082F04AtanPositive.hi) = q11EdgeS005G000082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082F04 : EV := ⟨⟨((7140171101419 : Rat) / 1099511627776), ((1785042775357 : Rat) / 274877906944)⟩, ⟨((4005536641747 : Rat) / 2199023255552), ((4005536641749 : Rat) / 2199023255552)⟩, ⟨((96007741165 : Rat) / 68719476736), ((768061929321 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G000082F04AtU_exact : edge q11EdgeS005G000082F04U q11EdgeS005G000082Y = q11EdgeS005G000082F04 := by
  refine q11Edge082_exact q11EdgeS005G000082F04U q11EdgeS005G000082Y q11EdgeS005G000082F04LogArgument q11EdgeS005G000082F04AtanArgument q11EdgeS005G000082F04LogValue q11EdgeS005G000082F04AtanValue q11EdgeS005G000082F04
    q11EdgeS005G000082F04LogArgument_exact q11EdgeS005G000082F04AtanArgument_exact q11EdgeS005G000082F04LogValue_exact q11EdgeS005G000082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F04U = N3.frac (2798080763351773818461) (459594294761086445000) := by simp only [q11EdgeS005G000082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (2798080763351773818461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082F04LogValue.lo = N3.frac (4005536641747) (1099511627776) := by simp only [q11EdgeS005G000082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082F04LogValue.hi = N3.frac (4005536641749) (1099511627776) := by simp only [q11EdgeS005G000082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (4005536641747 : Int) * (2199023255552 : Int) = (4005536641747 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) = N3.frac (4005536641747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (4005536641749 : Int) * (2199023255552 : Int) = (4005536641749 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) = N3.frac (4005536641749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082F04AtanValue.lo = N3.frac (96007741165) (68719476736) := by simp only [q11EdgeS005G000082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082F04AtanValue.hi = N3.frac (768061929321) (549755813888) := by simp only [q11EdgeS005G000082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((4005536641747 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1806513386195 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) - (1 : Rat)) = N3.frac (1806513386195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2798080763351773818461 : Int) * (1806513386195 : Int) * (202131708459729962465679638528000 : Int) = (1010954070929940675749545262709179 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) - (1 : Rat))) = N3.frac (1010954070929940675749545262709179) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (197394246542705041470390272 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (96007741165 : Int) * (197394246542705041470390272 : Int) = (294608095509902692702734375 : Int) * 91918858952217289 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.lo) = N3.frac (294608095509902692702734375) (197394246542705041470390272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (197394246542705041470390272 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1010954070929940675749545262709179 : Int) * 197394246542705041470390272 + (294608095509902692702734375 : Int) * 202131708459729962465679638528000) * (202131708459729962465679638528000 : Int) = (1312632760732081033077145262709179 : Int) * 202131708459729962465679638528000 * 197394246542705041470390272 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.lo)) = N3.frac (1312632760732081033077145262709179) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((4005536641749 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1806513386197 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) - (1 : Rat)) = N3.frac (1806513386197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2798080763351773818461 : Int) * (1806513386197 : Int) * (1010658542298649812328398192640000 : Int) = (5054770354655299540274429861182817 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) - (1 : Rat))) = N3.frac (5054770354655299540274429861182817) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (768061929321 : Int) * (1579153972341640331763122176 : Int) = (2356864764082290128508046875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.hi) = N3.frac (2356864764082290128508046875) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5054770354655299540274429861182817 : Int) * 1579153972341640331763122176 + (2356864764082290128508046875 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (6563163803667965222519579861182817 : Int) * 1010658542298649812328398192640000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.hi)) = N3.frac (6563163803667965222519579861182817) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (202131708459729962465679638528000 : Nat) := by decide +kernel
  have hInt79 : (7140171101419 : Int) * 202131708459729962465679638528000 ≤ (1312632760732081033077145262709179 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1312632760732081033077145262709179 : Int) * 1099511627776 < ((7140171101419 : Int)+1) * 202131708459729962465679638528000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.lo))) = N3.frac (7140171101419) 1099511627776 := root129_rdn_cert (7140171101419 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt83 : ((7140171101428 : Int)-1) * 1010658542298649812328398192640000 < (6563163803667965222519579861182817 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6563163803667965222519579861182817 : Int) * 1099511627776 ≤ (7140171101428 : Int) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.hi))) = N3.frac (7140171101428) 1099511627776 := root129_rup_cert (7140171101428 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082F04.g.lo = N3.frac (7140171101419) (1099511627776) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7140171101419 : Int) * 1099511627776 = (7140171101419 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.lo))) = q11EdgeS005G000082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082F04.g.hi = N3.frac (1785042775357) (274877906944) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7140171101428 : Int) * 274877906944 = (1785042775357 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F04AtanValue.hi))) = q11EdgeS005G000082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082F04.l.lo = N3.frac (4005536641747) (2199023255552) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4005536641747 : Int) * 2199023255552 = (4005536641747 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.lo) = q11EdgeS005G000082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082F04.l.hi = N3.frac (4005536641749) (2199023255552) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (4005536641749 : Int) * 2199023255552 = (4005536641749 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F04LogValue.hi) = q11EdgeS005G000082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082F04.a.lo = N3.frac (96007741165) (68719476736) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (96007741165 : Int) * 68719476736 = (96007741165 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082F04AtanValue.lo = q11EdgeS005G000082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082F04.a.hi = N3.frac (768061929321) (549755813888) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (768061929321 : Int) * 549755813888 = (768061929321 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082F04AtanValue.hi = q11EdgeS005G000082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082F04_exact : edge (q11EdgeS005G000082X + frequencyEdge 4) q11EdgeS005G000082Y = q11EdgeS005G000082F04 := by
  rw [q11EdgeS005G000082F04U_exact]
  exact q11EdgeS005G000082F04AtU_exact

end Li2Lean.P0.Q11Data
end
