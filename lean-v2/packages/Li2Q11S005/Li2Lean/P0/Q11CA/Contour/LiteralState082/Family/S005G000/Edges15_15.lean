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

def q11EdgeS005G000082E2U : Rat := ((-189282152595288074039 : Rat) / 459594294761086445000)
def q11EdgeS005G000082E2LogArgument : Rat := ((276883105527547615477598644949061945773521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082E2AtanArgument : Rat := ((-189282152595288074039 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082E2U_exact : q11EdgeS005G000082X - 2 = q11EdgeS005G000082E2U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 1 - (2 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (-189282152595288074039 : Int) * 459594294761086445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - (2 : Rat)) = N3.frac (-189282152595288074039) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082E2U = N3.frac (-189282152595288074039) (459594294761086445000) := by simp only [q11EdgeS005G000082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-189282152595288074039 : Int) * 459594294761086445000 = (-189282152595288074039 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - (2 : Rat)) = q11EdgeS005G000082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082E2LogArgument_exact : q11EdgeS005G000082E2U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082E2LogArgument := by
  have hBridge1 : q11EdgeS005G000082E2U = N3.frac (-189282152595288074039) (459594294761086445000) := by simp only [q11EdgeS005G000082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189282152595288074039 : Int) * (-189282152595288074039 : Int) * (211226915776940411304742236762738025000000 : Int) = (35827733291105919782442394949061945773521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2U * q11EdgeS005G000082E2U) = N3.frac (35827733291105919782442394949061945773521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2U ^ 2) = (q11EdgeS005G000082E2U * q11EdgeS005G000082E2U) := pow_two q11EdgeS005G000082E2U
  have hBridge8 : (q11EdgeS005G000082E2U ^ 2) = N3.frac (35827733291105919782442394949061945773521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35827733291105919782442394949061945773521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (276883105527547615477598644949061945773521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082E2U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082E2LogArgument = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276883105527547615477598644949061945773521 : Int) * 211226915776940411304742236762738025000000 = (276883105527547615477598644949061945773521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082E2U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082E2AtanArgument_exact : q11EdgeS005G000082E2U / q11EdgeS005G000082Y = q11EdgeS005G000082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G000082E2U = N3.frac (-189282152595288074039) (459594294761086445000) := by simp only [q11EdgeS005G000082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189282152595288074039 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (-189282152595288074039 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2U / q11EdgeS005G000082Y) = N3.frac (-189282152595288074039) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082E2AtanArgument = N3.frac (-189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-189282152595288074039 : Int) * 490973901787500000000 = (-189282152595288074039 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082E2U / q11EdgeS005G000082Y) = q11EdgeS005G000082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082E2LogK : Int := 0
def q11EdgeS005G000082E2LogDown : Rat := ((720637786483 : Rat) / 549755813888)
def q11EdgeS005G000082E2LogUp : Rat := ((1441275572967 : Rat) / 1099511627776)
def q11EdgeS005G000082E2LogY : Rat := ((170881972595 : Rat) / 1270393600371)
theorem q11EdgeS005G000082E2LogK_exact : logRed q11EdgeS005G000082E2LogArgument = q11EdgeS005G000082E2LogK := by
  have hBridge1 : q11EdgeS005G000082E2LogArgument = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (89210630543358199392766848592868007168881 : Int) * 276883105527547615477598644949061945773521 + (-116940193630438377875239319910518138980513 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082E2LogArgument.num = (276883105527547615477598644949061945773521 : Int) ∧ q11EdgeS005G000082E2LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (89210630543358199392766848592868007168881) (-116940193630438377875239319910518138980513) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 276883105527547615477598644949061945773521 := by decide +kernel
  have hInt6 : (276883105527547615477598644949061945773521 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 276883105527547615477598644949061945773521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (276883105527547615477598644949061945773521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (276883105527547615477598644949061945773521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082E2LogArgument / pow2z (0 : Int)) = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (276883105527547615477598644949061945773521 : Int) * 3 ≤ (4 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 211226915776940411304742236762738025000000 ≤ (276883105527547615477598644949061945773521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 137 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 276883105527547615477598644949061945773521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G000082E2LogDown_exact : rdn (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK) = q11EdgeS005G000082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G000082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G000082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogArgument = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (276883105527547615477598644949061945773521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (276883105527547615477598644949061945773521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK) = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (211226915776940411304742236762738025000000 : Nat) := by decide +kernel
  have hInt17 : (1441275572966 : Int) * 211226915776940411304742236762738025000000 ≤ (276883105527547615477598644949061945773521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (276883105527547615477598644949061945773521 : Int) * 1099511627776 < ((1441275572966 : Int)+1) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK)) = N3.frac (1441275572966) 1099511627776 := root129_rdn_cert (1441275572966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082E2LogDown = N3.frac (720637786483) (549755813888) := by simp only [q11EdgeS005G000082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1441275572966 : Int) * 549755813888 = (720637786483 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK)) = q11EdgeS005G000082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082E2LogUp_exact : rup (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK) = q11EdgeS005G000082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G000082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G000082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogArgument = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (276883105527547615477598644949061945773521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (276883105527547615477598644949061945773521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK) = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (211226915776940411304742236762738025000000 : Nat) := by decide +kernel
  have hInt17 : ((1441275572967 : Int)-1) * 211226915776940411304742236762738025000000 < (276883105527547615477598644949061945773521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (276883105527547615477598644949061945773521 : Int) * 1099511627776 ≤ (1441275572967 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK)) = N3.frac (1441275572967) 1099511627776 := root129_rup_cert (1441275572967 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082E2LogUp = N3.frac (1441275572967) (1099511627776) := by simp only [q11EdgeS005G000082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1441275572967 : Int) * 1099511627776 = (1441275572967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082E2LogArgument / pow2z q11EdgeS005G000082E2LogK)) = q11EdgeS005G000082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082E2LogY_exact : logCoordinate q11EdgeS005G000082E2LogDown = q11EdgeS005G000082E2LogY := by
  have hBridge1 : q11EdgeS005G000082E2LogDown = N3.frac (720637786483) (549755813888) := by simp only [q11EdgeS005G000082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((720637786483 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (170881972595 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082E2LogDown - (1 : Rat)) = N3.frac (170881972595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((720637786483 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1270393600371 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082E2LogDown + (1 : Rat)) = N3.frac (1270393600371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170881972595 : Int) * 549755813888 * (1270393600371 : Int) = (170881972595 : Int) * 549755813888 * (1270393600371 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082E2LogDown - (1 : Rat)) / (q11EdgeS005G000082E2LogDown + (1 : Rat))) = N3.frac (170881972595) (1270393600371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082E2LogDown = ((q11EdgeS005G000082E2LogDown - (1 : Rat)) / (q11EdgeS005G000082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082E2LogDown = N3.frac (170881972595) (1270393600371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (170881972595 : Int) * 1270393600371 = (170881972595 : Int) * 1270393600371 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082E2LogDown = q11EdgeS005G000082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082E2LogH0 : Rat := ((40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212 : Rat) / 40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737)
def q11EdgeS005G000082E2LogH1 : Rat := ((8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779 : Rat) / 24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257)
def q11EdgeS005G000082E2LogH2 : Rat := ((15615542764430558423486697044424981620302621709568011393218165633836432352 : Rat) / 77067490704438504611781982219971823837238449556349740438999976885141204885)
def q11EdgeS005G000082E2LogH3 : Rat := ((1383836548300173657536959472978903876220230064971 : Rat) / 9550467251525612318895393096010266817823739297897)
def q11EdgeS005G000082E2LogH4 : Rat := ((667248323537819909037788 : Rat) / 5917632966166504188238017)
def q11EdgeS005G000082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082E2LogP1 : Rat := ((29200648557958331034025 : Rat) / 1613899899863592051337641)
def q11EdgeS005G000082E2LogP2 : Rat := ((852677876205393957701579266674625425707700625 : Rat) / 2604672886779712450607834480730072768497383444881)
def q11EdgeS005G000082E2LogP3 : Rat := ((24898746996220009377369295784810160696714873966642264682361388765625 : Rat) / 4203681311151191160642653575634826754758460884891804023945453284644065721)
def q11EdgeS005G000082E2LogP4 : Rat := ((727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625 : Rat) / 6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161)
def q11EdgeS005G000082E2LogP5 : Rat := ((21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625 : Rat) / 10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201)
def q11EdgeS005G000082E2LogP6 : Rat := ((619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625 : Rat) / 17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841)
theorem q11EdgeS005G000082E2LogH6_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 6 0 = q11EdgeS005G000082E2LogH6 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082E2LogH5_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 5 1 = q11EdgeS005G000082E2LogH5 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29200648557958331034025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1613899899863592051337641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH6)) = q11EdgeS005G000082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 5 0 q11EdgeS005G000082E2LogH6 q11EdgeS005G000082E2LogH5 q11EdgeS005G000082E2LogH6_exact hBridge32
theorem q11EdgeS005G000082E2LogH4_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 4 2 = q11EdgeS005G000082E2LogH4 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH4 = N3.frac (667248323537819909037788) (5917632966166504188238017) := by simp only [q11EdgeS005G000082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17752898898499512564714051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29200648557958331034025 : Int) * (1 : Int) * (17752898898499512564714051 : Int) = (29200648557958331034025 : Int) * 1613899899863592051337641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH5) = N3.frac (29200648557958331034025) (17752898898499512564714051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17752898898499512564714051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5917632966166504188238017 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17752898898499512564714051 + (29200648557958331034025 : Int) * 9) * (5917632966166504188238017 : Int) = (667248323537819909037788 : Int) * 9 * 17752898898499512564714051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH5)) = N3.frac (667248323537819909037788) (5917632966166504188238017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5917632966166504188238017 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5917632966166504188238017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (667248323537819909037788 : Int) * 5917632966166504188238017 = (667248323537819909037788 : Int) * 5917632966166504188238017 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH5)) = q11EdgeS005G000082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 4 1 q11EdgeS005G000082E2LogH5 q11EdgeS005G000082E2LogH4 q11EdgeS005G000082E2LogH5_exact hBridge32
theorem q11EdgeS005G000082E2LogH3_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 3 3 = q11EdgeS005G000082E2LogH3 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH3 = N3.frac (1383836548300173657536959472978903876220230064971) (9550467251525612318895393096010266817823739297897) := by simp only [q11EdgeS005G000082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E2LogH4 = N3.frac (667248323537819909037788) (5917632966166504188238017) := by simp only [q11EdgeS005G000082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5917632966166504188238017 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9550467251525612318895393096010266817823739297897 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29200648557958331034025 : Int) * (667248323537819909037788 : Int) * (9550467251525612318895393096010266817823739297897 : Int) = (19484083796514754837617602120294330816838736700 : Int) * 1613899899863592051337641 * 5917632966166504188238017 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH4) = N3.frac (19484083796514754837617602120294330816838736700) (9550467251525612318895393096010266817823739297897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9550467251525612318895393096010266817823739297897 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9550467251525612318895393096010266817823739297897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9550467251525612318895393096010266817823739297897 + (19484083796514754837617602120294330816838736700 : Int) * 7) * (9550467251525612318895393096010266817823739297897 : Int) = (1383836548300173657536959472978903876220230064971 : Int) * 7 * 9550467251525612318895393096010266817823739297897 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH4)) = N3.frac (1383836548300173657536959472978903876220230064971) (9550467251525612318895393096010266817823739297897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9550467251525612318895393096010266817823739297897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9550467251525612318895393096010266817823739297897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1383836548300173657536959472978903876220230064971 : Int) * 9550467251525612318895393096010266817823739297897 = (1383836548300173657536959472978903876220230064971 : Int) * 9550467251525612318895393096010266817823739297897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH4)) = q11EdgeS005G000082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 3 2 q11EdgeS005G000082E2LogH4 q11EdgeS005G000082E2LogH3 q11EdgeS005G000082E2LogH4_exact hBridge32
theorem q11EdgeS005G000082E2LogH2_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 2 4 = q11EdgeS005G000082E2LogH2 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH2 = N3.frac (15615542764430558423486697044424981620302621709568011393218165633836432352) (77067490704438504611781982219971823837238449556349740438999976885141204885) := by simp only [q11EdgeS005G000082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E2LogH3 = N3.frac (1383836548300173657536959472978903876220230064971) (9550467251525612318895393096010266817823739297897) := by simp only [q11EdgeS005G000082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9550467251525612318895393096010266817823739297897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15413498140887700922356396443994364767447689911269948087799995377028240977 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29200648557958331034025 : Int) * (1383836548300173657536959472978903876220230064971 : Int) * (15413498140887700922356396443994364767447689911269948087799995377028240977 : Int) = (40408924708571500226060120086123370570986359659612661083634051361638275 : Int) * 1613899899863592051337641 * 9550467251525612318895393096010266817823739297897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH3) = N3.frac (40408924708571500226060120086123370570986359659612661083634051361638275) (15413498140887700922356396443994364767447689911269948087799995377028240977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15413498140887700922356396443994364767447689911269948087799995377028240977 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (77067490704438504611781982219971823837238449556349740438999976885141204885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15413498140887700922356396443994364767447689911269948087799995377028240977 + (40408924708571500226060120086123370570986359659612661083634051361638275 : Int) * 5) * (77067490704438504611781982219971823837238449556349740438999976885141204885 : Int) = (15615542764430558423486697044424981620302621709568011393218165633836432352 : Int) * 5 * 15413498140887700922356396443994364767447689911269948087799995377028240977 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH3)) = N3.frac (15615542764430558423486697044424981620302621709568011393218165633836432352) (77067490704438504611781982219971823837238449556349740438999976885141204885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77067490704438504611781982219971823837238449556349740438999976885141204885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77067490704438504611781982219971823837238449556349740438999976885141204885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15615542764430558423486697044424981620302621709568011393218165633836432352 : Int) * 77067490704438504611781982219971823837238449556349740438999976885141204885 = (15615542764430558423486697044424981620302621709568011393218165633836432352 : Int) * 77067490704438504611781982219971823837238449556349740438999976885141204885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH3)) = q11EdgeS005G000082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 2 3 q11EdgeS005G000082E2LogH3 q11EdgeS005G000082E2LogH2 q11EdgeS005G000082E2LogH3_exact hBridge32
theorem q11EdgeS005G000082E2LogH1_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 1 5 = q11EdgeS005G000082E2LogH1 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH1 = N3.frac (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779) (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257) := by simp only [q11EdgeS005G000082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E2LogH2 = N3.frac (15615542764430558423486697044424981620302621709568011393218165633836432352) (77067490704438504611781982219971823837238449556349740438999976885141204885) := by simp only [q11EdgeS005G000082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (77067490704438504611781982219971823837238449556349740438999976885141204885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29200648557958331034025 : Int) * (15615542764430558423486697044424981620302621709568011393218165633836432352 : Int) * (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) = (91196795261181167199957871800654536934011395304908051275816862699279710855549020761521824555360 : Int) * 1613899899863592051337641 * 77067490704438504611781982219971823837238449556349740438999976885141204885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH2) = N3.frac (91196795261181167199957871800654536934011395304908051275816862699279710855549020761521824555360) (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 + (91196795261181167199957871800654536934011395304908051275816862699279710855549020761521824555360 : Int) * 3) * (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) = (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779 : Int) * 3 * 24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH2)) = N3.frac (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779) (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779 : Int) * 24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 = (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779 : Int) * 24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH2)) = q11EdgeS005G000082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 1 4 q11EdgeS005G000082E2LogH2 q11EdgeS005G000082E2LogH1 q11EdgeS005G000082E2LogH2_exact hBridge32
theorem q11EdgeS005G000082E2LogH0_exact : hsum (q11EdgeS005G000082E2LogY ^ 2) 0 6 = q11EdgeS005G000082E2LogH0 := by
  have hBridge1 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge8 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E2LogH0 = N3.frac (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212) (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737) := by simp only [q11EdgeS005G000082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E2LogH1 = N3.frac (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779) (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257) := by simp only [q11EdgeS005G000082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29200648557958331034025 : Int) * (8383144497303288756103731401456081483572851858401867404864844737474002264415274511543143870793779 : Int) * (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) = (244793256276335596741756398827914158416284284782194284934852367737444338020047158370863465398589125065024046226607330475 : Int) * 1613899899863592051337641 * 24875843106126322766711320588966280839916521389290878060767083624324167660679176472344866138715257 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH1) = N3.frac (244793256276335596741756398827914158416284284782194284934852367737444338020047158370863465398589125065024046226607330475) (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 + (244793256276335596741756398827914158416284284782194284934852367737444338020047158370863465398589125065024046226607330475 : Int) * 1) * (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) = (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212 : Int) * 1 * 40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH1)) = N3.frac (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212) (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212 : Int) * 40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 = (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212 : Int) * 40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082E2LogY ^ 2) * q11EdgeS005G000082E2LogH1)) = q11EdgeS005G000082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 0 5 q11EdgeS005G000082E2LogH1 q11EdgeS005G000082E2LogH0 q11EdgeS005G000082E2LogH1_exact hBridge32
theorem q11EdgeS005G000082E2LogP0_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082E2LogP0 := by
  have hBridge1 : q11EdgeS005G000082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082E2LogP1_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082E2LogP1 := by
  have hBridge1 : q11EdgeS005G000082E2LogP1 = N3.frac (29200648557958331034025) (1613899899863592051337641) := by simp only [q11EdgeS005G000082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge10 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29200648557958331034025 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1 * 1613899899863592051337641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogP0 * (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29200648557958331034025 : Int) * 1613899899863592051337641 = (29200648557958331034025 : Int) * 1613899899863592051337641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E2LogP0 * (q11EdgeS005G000082E2LogY ^ 2)) = q11EdgeS005G000082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 0 q11EdgeS005G000082E2LogP0 q11EdgeS005G000082E2LogP1 q11EdgeS005G000082E2LogP0_exact hBridge19
theorem q11EdgeS005G000082E2LogP2_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082E2LogP2 := by
  have hBridge1 : q11EdgeS005G000082E2LogP2 = N3.frac (852677876205393957701579266674625425707700625) (2604672886779712450607834480730072768497383444881) := by simp only [q11EdgeS005G000082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E2LogP1 = N3.frac (29200648557958331034025) (1613899899863592051337641) := by simp only [q11EdgeS005G000082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge10 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge9.trans hBridge8
  have hInt11 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2604672886779712450607834480730072768497383444881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29200648557958331034025 : Int) * (29200648557958331034025 : Int) * (2604672886779712450607834480730072768497383444881 : Int) = (852677876205393957701579266674625425707700625 : Int) * 1613899899863592051337641 * 1613899899863592051337641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogP1 * (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (852677876205393957701579266674625425707700625) (2604672886779712450607834480730072768497383444881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2604672886779712450607834480730072768497383444881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2604672886779712450607834480730072768497383444881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (852677876205393957701579266674625425707700625 : Int) * 2604672886779712450607834480730072768497383444881 = (852677876205393957701579266674625425707700625 : Int) * 2604672886779712450607834480730072768497383444881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E2LogP1 * (q11EdgeS005G000082E2LogY ^ 2)) = q11EdgeS005G000082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 1 q11EdgeS005G000082E2LogP1 q11EdgeS005G000082E2LogP2 q11EdgeS005G000082E2LogP1_exact hBridge19
theorem q11EdgeS005G000082E2LogP3_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082E2LogP3 := by
  have hBridge1 : q11EdgeS005G000082E2LogP3 = N3.frac (24898746996220009377369295784810160696714873966642264682361388765625) (4203681311151191160642653575634826754758460884891804023945453284644065721) := by simp only [q11EdgeS005G000082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E2LogP2 = N3.frac (852677876205393957701579266674625425707700625) (2604672886779712450607834480730072768497383444881) := by simp only [q11EdgeS005G000082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge10 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge9.trans hBridge8
  have hInt11 : (2604672886779712450607834480730072768497383444881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4203681311151191160642653575634826754758460884891804023945453284644065721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (852677876205393957701579266674625425707700625 : Int) * (29200648557958331034025 : Int) * (4203681311151191160642653575634826754758460884891804023945453284644065721 : Int) = (24898746996220009377369295784810160696714873966642264682361388765625 : Int) * 2604672886779712450607834480730072768497383444881 * 1613899899863592051337641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogP2 * (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (24898746996220009377369295784810160696714873966642264682361388765625) (4203681311151191160642653575634826754758460884891804023945453284644065721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4203681311151191160642653575634826754758460884891804023945453284644065721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4203681311151191160642653575634826754758460884891804023945453284644065721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24898746996220009377369295784810160696714873966642264682361388765625 : Int) * 4203681311151191160642653575634826754758460884891804023945453284644065721 = (24898746996220009377369295784810160696714873966642264682361388765625 : Int) * 4203681311151191160642653575634826754758460884891804023945453284644065721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E2LogP2 * (q11EdgeS005G000082E2LogY ^ 2)) = q11EdgeS005G000082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 2 q11EdgeS005G000082E2LogP2 q11EdgeS005G000082E2LogP3 q11EdgeS005G000082E2LogP2_exact hBridge19
theorem q11EdgeS005G000082E2LogP4_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082E2LogP4 := by
  have hBridge1 : q11EdgeS005G000082E2LogP4 = N3.frac (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625) (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161) := by simp only [q11EdgeS005G000082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E2LogP3 = N3.frac (24898746996220009377369295784810160696714873966642264682361388765625) (4203681311151191160642653575634826754758460884891804023945453284644065721) := by simp only [q11EdgeS005G000082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge10 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge9.trans hBridge8
  have hInt11 : (4203681311151191160642653575634826754758460884891804023945453284644065721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24898746996220009377369295784810160696714873966642264682361388765625 : Int) * (29200648557958331034025 : Int) * (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 : Int) = (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625 : Int) * 4203681311151191160642653575634826754758460884891804023945453284644065721 * 1613899899863592051337641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogP3 * (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625) (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625 : Int) * 6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 = (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625 : Int) * 6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E2LogP3 * (q11EdgeS005G000082E2LogY ^ 2)) = q11EdgeS005G000082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 3 q11EdgeS005G000082E2LogP3 q11EdgeS005G000082E2LogP4 q11EdgeS005G000082E2LogP3_exact hBridge19
theorem q11EdgeS005G000082E2LogP5_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082E2LogP5 := by
  have hBridge1 : q11EdgeS005G000082E2LogP5 = N3.frac (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625) (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201) := by simp only [q11EdgeS005G000082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E2LogP4 = N3.frac (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625) (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161) := by simp only [q11EdgeS005G000082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge10 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge9.trans hBridge8
  have hInt11 : (6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (727059560570141143234619579767832515131208494323278491921257985081778795327621424625390625 : Int) * (29200648557958331034025 : Int) * (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 : Int) = (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625 : Int) * 6784320847125360754557632887899894774522687651624784925663750079361136634730684492457690765104161 * 1613899899863592051337641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogP4 * (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625) (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625 : Int) * 10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 = (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625 : Int) * 10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E2LogP4 * (q11EdgeS005G000082E2LogY ^ 2)) = q11EdgeS005G000082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 4 q11EdgeS005G000082E2LogP4 q11EdgeS005G000082E2LogP5 q11EdgeS005G000082E2LogP4_exact hBridge19
theorem q11EdgeS005G000082E2LogP6_exact : (q11EdgeS005G000082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082E2LogP6 := by
  have hBridge1 : q11EdgeS005G000082E2LogP6 = N3.frac (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625) (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841) := by simp only [q11EdgeS005G000082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E2LogP5 = N3.frac (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625) (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201) := by simp only [q11EdgeS005G000082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge10 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge9.trans hBridge8
  have hInt11 : (10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21230610708912309811959270024727733543040221889085892281542308959493913280498915992342335297972572320925791015625 : Int) * (29200648557958331034025 : Int) * (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 : Int) = (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625 : Int) * 10949214735818099719420840130748306212608910311083426324089085038812264873789982591202216575537372403657707794244745024201 * 1613899899863592051337641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E2LogP5 * (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625) (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625 : Int) * 17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 = (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625 : Int) * 17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E2LogP5 * (q11EdgeS005G000082E2LogY ^ 2)) = q11EdgeS005G000082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2LogY ^ 2) 5 q11EdgeS005G000082E2LogP5 q11EdgeS005G000082E2LogP6 q11EdgeS005G000082E2LogP5_exact hBridge19
def q11EdgeS005G000082E2LogPositive : QI := ⟨((297596488509 : Rat) / 1099511627776), ((74399122133 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082E2LogPositive_exact : logPos q11EdgeS005G000082E2LogArgument q11EdgeS005G000082E2LogK = q11EdgeS005G000082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082E2LogArgument q11EdgeS005G000082E2LogK q11EdgeS005G000082E2LogDown q11EdgeS005G000082E2LogUp q11EdgeS005G000082E2LogY q11EdgeS005G000082E2LogH0 q11EdgeS005G000082E2LogP6 q11EdgeS005G000082E2LogPositive
    q11EdgeS005G000082E2LogDown_exact q11EdgeS005G000082E2LogUp_exact q11EdgeS005G000082E2LogY_exact q11EdgeS005G000082E2LogH0_exact q11EdgeS005G000082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E2LogDown = N3.frac (720637786483) (549755813888) := by simp only [q11EdgeS005G000082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082E2LogUp = N3.frac (1441275572967) (1099511627776) := by simp only [q11EdgeS005G000082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082E2LogY = N3.frac (170881972595) (1270393600371) := by simp only [q11EdgeS005G000082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082E2LogH0 = N3.frac (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212) (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737) := by simp only [q11EdgeS005G000082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082E2LogP6 = N3.frac (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625) (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841) := by simp only [q11EdgeS005G000082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (720637786483 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1270393600371 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1270393600371 ≤ (170881972595 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (170881972595 : Int) * (40391913954276034567951503544905036937982288758754757473261497510049082208583316659445657575702287938476619291790672419212 : Int) * (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) = (6902249933394195422105961494049507873913752182268907032871742662780868003072036391173599805742912505381560703868021992816407335495140 : Int) * 1270393600371 * 40147120697999698971209747146077122779566004473972563188326645142311637870563269501074794110303698813411595245564065088737 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0) = N3.frac (6902249933394195422105961494049507873913752182268907032871742662780868003072036391173599805742912505381560703868021992816407335495140) (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6902249933394195422105961494049507873913752182268907032871742662780868003072036391173599805742912505381560703868021992816407335495140 : Int) * (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) = (13804499866788390844211922988099015747827504364537814065743485325561736006144072782347199611485825010763121407736043985632814670990280 : Int) * 1 * 51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) = N3.frac (13804499866788390844211922988099015747827504364537814065743485325561736006144072782347199611485825010763121407736043985632814670990280) (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (22449044725654868560340556828951635832283935072270625321164817125346184557572467147319563502134834958998523504714986524025329845044392941074342570746267291011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (170881972595 : Int) * (619947601981774939663779571735485327355439468903892187185208983864704317651421631266649642299585998136509152042895628152419961181640625 : Int) * (22449044725654868560340556828951635832283935072270625321164817125346184557572467147319563502134834958998523504714986524025329845044392941074342570746267291011 : Int) = (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * 1270393600371 * 17670936565721797633786701937743365058971602687066560099376384868813528162643961839054174753277831473279185307709680507572643924477376180967249841 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) = N3.frac (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875) (22449044725654868560340556828951635832283935072270625321164817125346184557572467147319563502134834958998523504714986524025329845044392941074342570746267291011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1270393600371 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (170881972595 : Int) * (170881972595 : Int) * (1613899899863592051337641 : Int) = (29200648557958331034025 : Int) * 1270393600371 * 1270393600371 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) = N3.frac (29200648557958331034025) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082E2LogY ^ 2) = (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogY) := pow_two q11EdgeS005G000082E2LogY
  have hBridge38 : (q11EdgeS005G000082E2LogY ^ 2) = N3.frac (29200648557958331034025) (1613899899863592051337641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1613899899863592051337641 - (29200648557958331034025 : Int) * 1) * (1613899899863592051337641 : Int) = (1584699251305633720303616 : Int) * 1 * 1613899899863592051337641 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2)) = N3.frac (1584699251305633720303616) (1613899899863592051337641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22449044725654868560340556828951635832283935072270625321164817125346184557572467147319563502134834958998523504714986524025329845044392941074342570746267291011 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1613899899863592051337641 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22042869184314825421889180798156484630589535537912539327510435624362823159775156440294155685002534175687337719932100583992745869055218455811766233125655412736 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1584699251305633720303616 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * 1613899899863592051337641 * (22042869184314825421889180798156484630589535537912539327510435624362823159775156440294155685002534175687337719932100583992745869055218455811766233125655412736 : Int) = (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * 22449044725654868560340556828951635832283935072270625321164817125346184557572467147319563502134834958998523504714986524025329845044392941074342570746267291011 * (1584699251305633720303616 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))) = N3.frac (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875) (22042869184314825421889180798156484630589535537912539327510435624362823159775156440294155685002534175687337719932100583992745869055218455811766233125655412736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (22042869184314825421889180798156484630589535537912539327510435624362823159775156440294155685002534175687337719932100583992745869055218455811766233125655412736 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * (11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 : Int) = (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * 1 * 22042869184314825421889180798156484630589535537912539327510435624362823159775156440294155685002534175687337719932100583992745869055218455811766233125655412736 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2)))) = N3.frac (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875) (11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G000082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G000082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G000082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1441275572967 : Int) * 549755813888 - (720637786483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082E2LogUp - q11EdgeS005G000082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1441275572966 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (720637786483 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1441275572966 : Int) = (1 : Int) * 1099511627776 * (720637786483 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082E2LogUp - q11EdgeS005G000082E2LogDown) / q11EdgeS005G000082E2LogDown) = N3.frac (1) (1441275572966) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((13804499866788390844211922988099015747827504364537814065743485325561736006144072782347199611485825010763121407736043985632814670990280 : Int) * 11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 - (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * 51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427) * (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) = (32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095 : Int) * 51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 * 11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) = N3.frac (32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095) (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095 : Int) * 1 + (0 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) * (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) = (32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogK : Rat) * L2.lo)) = N3.frac (32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095) (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((13804499866788390844211922988099015747827504364537814065743485325561736006144072782347199611485825010763121407736043985632814670990280 : Int) * 11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 + (105937869132185632929083759291424040298176811149416259419417491770116200396688405956897819312904407313408677988360778994387138289572077098388671875 : Int) * 51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427) * (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) = (32813970906487741656756841096113091454978538690756061553198513422021882126068071267508474124420938476041168804163736844163822480264076386666554877165752669345 : Int) * 51002645208060932153909335350313458076769475412525098509889585641132979304078823619219584543946261643808357025530718514819185031121427 * 11021434592157412710944590399078242315294767768956269663755217812181411579887578220147077842501267087843668859966050291996372934527609227905883116562827706368 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) = N3.frac (32813970906487741656756841096113091454978538690756061553198513422021882126068071267508474124420938476041168804163736844163822480264076386666554877165752669345) (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1441275572966 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((32813970906487741656756841096113091454978538690756061553198513422021882126068071267508474124420938476041168804163736844163822480264076386666554877165752669345 : Int) * 1441275572966 + (1 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) * (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) = (32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 * 1441275572966 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogUp - q11EdgeS005G000082E2LogDown) / q11EdgeS005G000082E2LogDown)) = N3.frac (32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873) (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873 : Int) * 1 + (0 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) * (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Int) = (32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogUp - q11EdgeS005G000082E2LogDown) / q11EdgeS005G000082E2LogDown)) + ((q11EdgeS005G000082E2LogK : Rat) * L2.hi)) = N3.frac (32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873) (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Nat) := by decide +kernel
  have hInt113 : (297596488509 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 ≤ (32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (32813970904157108535848757171673248750567209804196171707911355714794697307125514858781329193369186451157271843268745928419885342387559344295969181001201888095 : Int) * 1099511627776 < ((297596488509 : Int)+1) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogK : Rat) * L2.lo))) = N3.frac (297596488509) 1099511627776 := root129_rdn_cert (297596488509 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 : Nat) := by decide +kernel
  have hInt117 : ((297596488532 : Int)-1) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 < (32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (32813970906571858658937236418676796581587956804978804063622016042263477301581539685491730464971607457542208011283717424381222649120855941634377957294975603873 : Int) * 1099511627776 ≤ (297596488532 : Int) * 121235780513731539820390494389860665468242445458518966301307395933995527378763360421617856267513937966280357459626553211960102279803701506964714282191104770048 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogUp - q11EdgeS005G000082E2LogDown) / q11EdgeS005G000082E2LogDown)) + ((q11EdgeS005G000082E2LogK : Rat) * L2.hi))) = N3.frac (297596488532) 1099511627776 := root129_rup_cert (297596488532 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082E2LogPositive.lo = N3.frac (297596488509) (1099511627776) := by simp only [q11EdgeS005G000082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082E2LogPositive.hi = N3.frac (74399122133) (274877906944) := by simp only [q11EdgeS005G000082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (297596488509 : Int) * 1099511627776 = (297596488509 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogK : Rat) * L2.lo))) = q11EdgeS005G000082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (297596488532 : Int) * 274877906944 = (74399122133 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082E2LogY * q11EdgeS005G000082E2LogP6) / ((1 : Rat) - (q11EdgeS005G000082E2LogY ^ 2))))) + ((q11EdgeS005G000082E2LogUp - q11EdgeS005G000082E2LogDown) / q11EdgeS005G000082E2LogDown)) + ((q11EdgeS005G000082E2LogK : Rat) * L2.hi))) = q11EdgeS005G000082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082E2LogValue : QI := ⟨((297596488509 : Rat) / 1099511627776), ((74399122133 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082E2LogValue_exact : logI q11EdgeS005G000082E2LogArgument = q11EdgeS005G000082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082E2LogArgument q11EdgeS005G000082E2LogK q11EdgeS005G000082E2LogPositive q11EdgeS005G000082E2LogValue q11EdgeS005G000082E2LogK_exact q11EdgeS005G000082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E2LogArgument = N3.frac (276883105527547615477598644949061945773521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (276883105527547615477598644949061945773521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082E2LogPositive.lo = N3.frac (297596488509) (1099511627776) := by simp only [q11EdgeS005G000082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082E2LogPositive.hi = N3.frac (74399122133) (274877906944) := by simp only [q11EdgeS005G000082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082E2LogValue.lo = N3.frac (297596488509) (1099511627776) := by simp only [q11EdgeS005G000082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082E2LogValue.hi = N3.frac (74399122133) (274877906944) := by simp only [q11EdgeS005G000082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (297596488509 : Int) * 1099511627776 = (297596488509 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082E2LogPositive.lo = q11EdgeS005G000082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (74399122133 : Int) * 274877906944 = (74399122133 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082E2LogPositive.hi = q11EdgeS005G000082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082E2AtanMagnitude : Rat := ((189282152595288074039 : Rat) / 490973901787500000000)
def q11EdgeS005G000082E2AtanReduced : Rat := ((189282152595288074039 : Rat) / 490973901787500000000)
def q11EdgeS005G000082E2AtanRatio : Rat := ((-112409596596923851922 : Rat) / 1171229956170288074039)
def q11EdgeS005G000082E2AtanDown : Rat := ((-26381595237 : Rat) / 274877906944)
def q11EdgeS005G000082E2AtanUp : Rat := ((-105526380947 : Rat) / 1099511627776)
def q11EdgeS005G000082E2AtanIndex : Nat := 2
theorem q11EdgeS005G000082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082E2AtanArgument = q11EdgeS005G000082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082E2AtanArgument = N3.frac (-189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-189282152595288074039 : Int) * 1 < (0 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G000082E2AtanArgument) = N3.frac (189282152595288074039) (490973901787500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-189282152595288074039) (490973901787500000000))
  have hBridge8 : q11EdgeS005G000082E2AtanMagnitude = N3.frac (189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (189282152595288074039 : Int) * 490973901787500000000 = (189282152595288074039 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G000082E2AtanArgument) = q11EdgeS005G000082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G000082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082E2AtanMagnitude = q11EdgeS005G000082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G000082E2AtanMagnitude = N3.frac (189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (189282152595288074039 : Int) * 1 ≤ (1 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082E2AtanReduced = N3.frac (189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (189282152595288074039 : Int) * 490973901787500000000 = (189282152595288074039 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082E2AtanMagnitude = q11EdgeS005G000082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082E2AtanIndex_exact : atIdx q11EdgeS005G000082E2AtanReduced = q11EdgeS005G000082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G000082E2AtanReduced = N3.frac (189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 490973901787500000000 ≤ (189282152595288074039 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 490973901787500000000 ≤ (189282152595288074039 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (189282152595288074039 : Int) * 8 < (5 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G000082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G000082E2AtanIndex]
theorem q11EdgeS005G000082E2AtanRatio_exact : (q11EdgeS005G000082E2AtanReduced - (q11EdgeS005G000082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082E2AtanReduced * ((q11EdgeS005G000082E2AtanIndex : Rat) / 4)) = q11EdgeS005G000082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G000082E2AtanReduced = N3.frac (189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G000082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G000082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((189282152595288074039 : Int) * 2 - (1 : Int) * 490973901787500000000) * (490973901787500000000 : Int) = (-56204798298461925961 : Int) * 490973901787500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082E2AtanReduced - ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-56204798298461925961) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (981947803575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189282152595288074039 : Int) * (1 : Int) * (981947803575000000000 : Int) = (189282152595288074039 : Int) * 490973901787500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082E2AtanReduced * ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (189282152595288074039) (981947803575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (981947803575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (981947803575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 981947803575000000000 + (189282152595288074039 : Int) * 1) * (981947803575000000000 : Int) = (1171229956170288074039 : Int) * 1 * 981947803575000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082E2AtanReduced * ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1171229956170288074039) (981947803575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (981947803575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1171229956170288074039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1171229956170288074039 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-56204798298461925961 : Int) * 981947803575000000000 * (1171229956170288074039 : Int) = (-112409596596923851922 : Int) * 490973901787500000000 * (1171229956170288074039 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082E2AtanReduced - ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082E2AtanReduced * ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-112409596596923851922) (1171229956170288074039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082E2AtanRatio = N3.frac (-112409596596923851922) (1171229956170288074039) := by simp only [q11EdgeS005G000082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1171229956170288074039 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1171229956170288074039 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-112409596596923851922 : Int) * 1171229956170288074039 = (-112409596596923851922 : Int) * 1171229956170288074039 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082E2AtanReduced - ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082E2AtanReduced * ((q11EdgeS005G000082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082E2AtanDown_exact : rdn q11EdgeS005G000082E2AtanRatio = q11EdgeS005G000082E2AtanDown := by
  have hBridge1 : q11EdgeS005G000082E2AtanRatio = N3.frac (-112409596596923851922) (1171229956170288074039) := by simp only [q11EdgeS005G000082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1171229956170288074039 : Nat) := by decide +kernel
  have hInt3 : (-105526380948 : Int) * 1171229956170288074039 ≤ (-112409596596923851922 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-112409596596923851922 : Int) * 1099511627776 < ((-105526380948 : Int)+1) * 1171229956170288074039 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082E2AtanRatio) = N3.frac (-105526380948) 1099511627776 := root129_rdn_cert (-105526380948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-105526380948 : Int) * 274877906944 = (-26381595237 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082E2AtanRatio) = q11EdgeS005G000082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082E2AtanUp_exact : rup q11EdgeS005G000082E2AtanRatio = q11EdgeS005G000082E2AtanUp := by
  have hBridge1 : q11EdgeS005G000082E2AtanRatio = N3.frac (-112409596596923851922) (1171229956170288074039) := by simp only [q11EdgeS005G000082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1171229956170288074039 : Nat) := by decide +kernel
  have hInt3 : ((-105526380947 : Int)-1) * 1171229956170288074039 < (-112409596596923851922 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-112409596596923851922 : Int) * 1099511627776 ≤ (-105526380947 : Int) * 1171229956170288074039 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082E2AtanRatio) = N3.frac (-105526380947) 1099511627776 := root129_rup_cert (-105526380947 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082E2AtanUp = N3.frac (-105526380947) (1099511627776) := by simp only [q11EdgeS005G000082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-105526380947 : Int) * 1099511627776 = (-105526380947 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082E2AtanRatio) = q11EdgeS005G000082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082E2AtanH0 : Rat := ((945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G000082E2AtanH1 : Rat := ((12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G000082E2AtanH2 : Rat := ((32997671593999059928166077594359950650496893672299605846569402027110917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G000082E2AtanH3 : Rat := ((62352374777711091287722472050973262175866548631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G000082E2AtanH4 : Rat := ((824872603879817447834975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G000082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082E2AtanP1 : Rat := ((695988567248901086169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G000082E2AtanP2 : Rat := ((484400085741178109636963410342107963096561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G000082E2AtanP3 : Rat := ((337136921650247392899335015093763060099925492909885201528564809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G000082E2AtanP4 : Rat := ((234643443066060704165913780428236506171133655653520342407615166080097943039810026721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G000082E2AtanP5 : Rat := ((163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G000082E2AtanP6 : Rat := ((113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G000082E2AtanH6_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 6 0 = q11EdgeS005G000082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082E2AtanH5_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 5 1 = q11EdgeS005G000082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-695988567248901086169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH6)) = q11EdgeS005G000082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E2AtanDown ^ 2) 5 0 q11EdgeS005G000082E2AtanH6 q11EdgeS005G000082E2AtanH5 q11EdgeS005G000082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ac281499e813595 : q11EdgeS005G000082E2AtanH4 = N3.frac (824872603879817447834975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanH4_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 4 2 = q11EdgeS005G000082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH4 = N3.frac (824872603879817447834975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ac281499e813595
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-695988567248901086169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-695988567248901086169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH5) = N3.frac (-695988567248901086169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-695988567248901086169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824872603879817447834975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH5)) = N3.frac (824872603879817447834975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824872603879817447834975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824872603879817447834975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH5)) = q11EdgeS005G000082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E2AtanDown ^ 2) 4 1 q11EdgeS005G000082E2AtanH5 q11EdgeS005G000082E2AtanH4 q11EdgeS005G000082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_48283c703983ff1b : q11EdgeS005G000082E2AtanH3 = N3.frac (62352374777711091287722472050973262175866548631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanH3_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 3 3 = q11EdgeS005G000082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH3 = N3.frac (62352374777711091287722472050973262175866548631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48283c703983ff1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E2AtanH4 = N3.frac (824872603879817447834975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ac281499e813595
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-695988567248901086169 : Int) * (824872603879817447834975 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-63789100193020496977444372114931974996328975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH4) = N3.frac (-63789100193020496977444372114931974996328975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-63789100193020496977444372114931974996328975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62352374777711091287722472050973262175866548631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH4)) = N3.frac (62352374777711091287722472050973262175866548631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62352374777711091287722472050973262175866548631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62352374777711091287722472050973262175866548631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH4)) = q11EdgeS005G000082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E2AtanDown ^ 2) 3 2 q11EdgeS005G000082E2AtanH4 q11EdgeS005G000082E2AtanH3 q11EdgeS005G000082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e2509aac5e480dc : q11EdgeS005G000082E2AtanH2 = N3.frac (32997671593999059928166077594359950650496893672299605846569402027110917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanH2_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 2 4 = q11EdgeS005G000082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH2 = N3.frac (32997671593999059928166077594359950650496893672299605846569402027110917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e2509aac5e480dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E2AtanH3 = N3.frac (62352374777711091287722472050973262175866548631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48283c703983ff1b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-695988567248901086169 : Int) * (62352374777711091287722472050973262175866548631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-43396539986105659772736998569646867884813651254075890030049159984639 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH3) = N3.frac (-43396539986105659772736998569646867884813651254075890030049159984639) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-43396539986105659772736998569646867884813651254075890030049159984639 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32997671593999059928166077594359950650496893672299605846569402027110917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH3)) = N3.frac (32997671593999059928166077594359950650496893672299605846569402027110917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32997671593999059928166077594359950650496893672299605846569402027110917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32997671593999059928166077594359950650496893672299605846569402027110917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH3)) = q11EdgeS005G000082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E2AtanDown ^ 2) 2 3 q11EdgeS005G000082E2AtanH3 q11EdgeS005G000082E2AtanH2 q11EdgeS005G000082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f0b5fd4d4155f6a2 : q11EdgeS005G000082E2AtanH1 = N3.frac (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanH1_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 1 5 = q11EdgeS005G000082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH1 = N3.frac (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f0b5fd4d4155f6a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E2AtanH2 = N3.frac (32997671593999059928166077594359950650496893672299605846569402027110917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e2509aac5e480dc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-695988567248901086169 : Int) * (32997671593999059928166077594359950650496893672299605846569402027110917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-22966002175257167819545754881394849164886577170197085202414535026097529199874676626337606973 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH2) = N3.frac (-22966002175257167819545754881394849164886577170197085202414535026097529199874676626337606973) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-22966002175257167819545754881394849164886577170197085202414535026097529199874676626337606973 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH2)) = N3.frac (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH2)) = q11EdgeS005G000082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E2AtanDown ^ 2) 1 4 q11EdgeS005G000082E2AtanH2 q11EdgeS005G000082E2AtanH1 q11EdgeS005G000082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0dfe3af1051433d2 : q11EdgeS005G000082E2AtanH0 = N3.frac (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanH0_exact : hsum (-q11EdgeS005G000082E2AtanDown ^ 2) 0 6 = q11EdgeS005G000082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge8 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (-695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E2AtanH0 = N3.frac (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0dfe3af1051433d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E2AtanH1 = N3.frac (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f0b5fd4d4155f6a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-695988567248901086169 : Int) * (12479243607694662787954988175957584924582385573471576048311381562944696218942530080210715015241 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2895136959623138605286589591704281890572764196041523715685997484752362370338021832284264590352122803110867429767243 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH1) = N3.frac (-2895136959623138605286589591704281890572764196041523715685997484752362370338021832284264590352122803110867429767243) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2895136959623138605286589591704281890572764196041523715685997484752362370338021832284264590352122803110867429767243 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH1)) = N3.frac (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082E2AtanDown ^ 2)) * q11EdgeS005G000082E2AtanH1)) = q11EdgeS005G000082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E2AtanDown ^ 2) 0 5 q11EdgeS005G000082E2AtanH1 q11EdgeS005G000082E2AtanH0 q11EdgeS005G000082E2AtanH1_exact hBridge33
theorem q11EdgeS005G000082E2AtanP0_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1e291f895bf66be : q11EdgeS005G000082E2AtanP1 = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanP1_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP1 = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1e291f895bf66be
  have hBridge2 : q11EdgeS005G000082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge10 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (695988567248901086169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E2AtanP0 * (q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695988567248901086169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (695988567248901086169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E2AtanP0 * (q11EdgeS005G000082E2AtanDown ^ 2)) = q11EdgeS005G000082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2AtanDown ^ 2) 0 q11EdgeS005G000082E2AtanP0 q11EdgeS005G000082E2AtanP1 q11EdgeS005G000082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f09f4f926b643e91 : q11EdgeS005G000082E2AtanP2 = N3.frac (484400085741178109636963410342107963096561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanP2_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP2 = N3.frac (484400085741178109636963410342107963096561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f09f4f926b643e91
  have hBridge2 : q11EdgeS005G000082E2AtanP1 = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1e291f895bf66be
  have hBridge3 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge10 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (695988567248901086169 : Int) * (695988567248901086169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (484400085741178109636963410342107963096561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E2AtanP1 * (q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (484400085741178109636963410342107963096561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (484400085741178109636963410342107963096561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (484400085741178109636963410342107963096561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E2AtanP1 * (q11EdgeS005G000082E2AtanDown ^ 2)) = q11EdgeS005G000082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2AtanDown ^ 2) 1 q11EdgeS005G000082E2AtanP1 q11EdgeS005G000082E2AtanP2 q11EdgeS005G000082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_66563cc3c18c1490 : q11EdgeS005G000082E2AtanP3 = N3.frac (337136921650247392899335015093763060099925492909885201528564809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanP3_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP3 = N3.frac (337136921650247392899335015093763060099925492909885201528564809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_66563cc3c18c1490
  have hBridge2 : q11EdgeS005G000082E2AtanP2 = N3.frac (484400085741178109636963410342107963096561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f09f4f926b643e91
  have hBridge3 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge10 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (484400085741178109636963410342107963096561 : Int) * (695988567248901086169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (337136921650247392899335015093763060099925492909885201528564809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E2AtanP2 * (q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (337136921650247392899335015093763060099925492909885201528564809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (337136921650247392899335015093763060099925492909885201528564809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (337136921650247392899335015093763060099925492909885201528564809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E2AtanP2 * (q11EdgeS005G000082E2AtanDown ^ 2)) = q11EdgeS005G000082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2AtanDown ^ 2) 2 q11EdgeS005G000082E2AtanP2 q11EdgeS005G000082E2AtanP3 q11EdgeS005G000082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_81810959a29ab894 : q11EdgeS005G000082E2AtanP4 = N3.frac (234643443066060704165913780428236506171133655653520342407615166080097943039810026721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanP4_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP4 = N3.frac (234643443066060704165913780428236506171133655653520342407615166080097943039810026721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_81810959a29ab894
  have hBridge2 : q11EdgeS005G000082E2AtanP3 = N3.frac (337136921650247392899335015093763060099925492909885201528564809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_66563cc3c18c1490
  have hBridge3 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge10 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (337136921650247392899335015093763060099925492909885201528564809 : Int) * (695988567248901086169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (234643443066060704165913780428236506171133655653520342407615166080097943039810026721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E2AtanP3 * (q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (234643443066060704165913780428236506171133655653520342407615166080097943039810026721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234643443066060704165913780428236506171133655653520342407615166080097943039810026721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (234643443066060704165913780428236506171133655653520342407615166080097943039810026721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E2AtanP3 * (q11EdgeS005G000082E2AtanDown ^ 2)) = q11EdgeS005G000082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2AtanDown ^ 2) 3 q11EdgeS005G000082E2AtanP3 q11EdgeS005G000082E2AtanP4 q11EdgeS005G000082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5f6b6ceff06c349 : q11EdgeS005G000082E2AtanP5 = N3.frac (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanP5_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP5 = N3.frac (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b5f6b6ceff06c349
  have hBridge2 : q11EdgeS005G000082E2AtanP4 = N3.frac (234643443066060704165913780428236506171133655653520342407615166080097943039810026721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_81810959a29ab894
  have hBridge3 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge10 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234643443066060704165913780428236506171133655653520342407615166080097943039810026721 : Int) * (695988567248901086169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E2AtanP4 * (q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E2AtanP4 * (q11EdgeS005G000082E2AtanDown ^ 2)) = q11EdgeS005G000082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2AtanDown ^ 2) 4 q11EdgeS005G000082E2AtanP4 q11EdgeS005G000082E2AtanP5 q11EdgeS005G000082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_990576cd0508ca20 : q11EdgeS005G000082E2AtanP6 = N3.frac (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanP6_exact : (q11EdgeS005G000082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G000082E2AtanP6 = N3.frac (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_990576cd0508ca20
  have hBridge2 : q11EdgeS005G000082E2AtanP5 = N3.frac (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b5f6b6ceff06c349
  have hBridge3 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26381595237 : Int) * (-26381595237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695988567248901086169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E2AtanDown ^ 2) = (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanDown) := pow_two q11EdgeS005G000082E2AtanDown
  have hBridge10 : (q11EdgeS005G000082E2AtanDown ^ 2) = N3.frac (695988567248901086169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163309153753896683669021683172785895402127010106977909903858250081346581970218708526291908065273813521849 : Int) * (695988567248901086169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E2AtanP5 * (q11EdgeS005G000082E2AtanDown ^ 2)) = N3.frac (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E2AtanP5 * (q11EdgeS005G000082E2AtanDown ^ 2)) = q11EdgeS005G000082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E2AtanDown ^ 2) 5 q11EdgeS005G000082E2AtanP5 q11EdgeS005G000082E2AtanP6 q11EdgeS005G000082E2AtanP5_exact hBridge19
def q11EdgeS005G000082E2AtanSeries : QI := ⟨((-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117 : Rat) / (5005 * 2 ^ 494)), ((-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G000082E2AtanShifted : QI := ⟨((8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Rat) / (477313995361328125 * 2 ^ 494)), ((1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G000082E2AtanPositive : QI := ⟨((8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Rat) / (477313995361328125 * 2 ^ 494)), ((1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G000082E2AtanValue : QI := ⟨((-25286361883 : Rat) / 68719476736), ((-202290895063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b62a2b509c6c085c : q11EdgeS005G000082E2AtanSeries.lo = N3.frac (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de26fa058c7a275d : q11EdgeS005G000082E2AtanSeries.hi = N3.frac (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanSeries_exact : atser q11EdgeS005G000082E2AtanRatio = q11EdgeS005G000082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082E2AtanRatio q11EdgeS005G000082E2AtanDown q11EdgeS005G000082E2AtanUp q11EdgeS005G000082E2AtanH0 q11EdgeS005G000082E2AtanP6 q11EdgeS005G000082E2AtanSeries
    q11EdgeS005G000082E2AtanDown_exact q11EdgeS005G000082E2AtanUp_exact q11EdgeS005G000082E2AtanH0_exact q11EdgeS005G000082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E2AtanDown = N3.frac (-26381595237) (274877906944) := by simp only [q11EdgeS005G000082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082E2AtanUp = N3.frac (-105526380947) (1099511627776) := by simp only [q11EdgeS005G000082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082E2AtanH0 = N3.frac (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0dfe3af1051433d2
  have hBridge7 : q11EdgeS005G000082E2AtanP6 = N3.frac (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_990576cd0508ca20
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-26381595237 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-26381595237 : Int) * (945215637141119017440177812818001425294158461999533286731819812554910317756313608504871517167816159803798618586990517 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-24936296350740065767349914919072463949399582205010132853467132863240854839882119620810401108611422531171524490621728693451367529 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanH0) = N3.frac (-24936296350740065767349914919072463949399582205010132853467132863240854839882119620810401108611422531171524490621728693451367529) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G000082E2AtanDown) = N3.frac (26381595237) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-26381595237) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (26381595237 : Int) * (113661303939805049283539811844781769778057265983622708063160653906403781824859352482327615480724141147099052236363975313206481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) = N3.frac (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) / (13 : Rat)) = N3.frac (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-24936296350740065767349914919072463949399582205010132853467132863240854839882119620810401108611422531171524490621728693451367529 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanH0) - (((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) / (13 : Rat))) = N3.frac (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-24936296350740065767349914919072463949399582205010132853467132863240854839882119620810401108611422531171524490621728693451367529 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2998566514649570222887184162664170920881226115386782955044120602262987454389496661642678347239839467397224072846074049321273682347130997 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-24493732659475868466422335264870325144843415771518159536216643299117588196436610494215590691686501938379420228267740057155632377905295482288749573820427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanH0) + (((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) / (13 : Rat))) = N3.frac (-24493732659475868466422335264870325144843415771518159536216643299117588196436610494215590691686501938379420228267740057155632377905295482288749573820427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-105526380947 : Int) * 274877906944 - (-26381595237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G000082E2AtanUp - q11EdgeS005G000082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-24493732659475868466422335264870325144843415771518159536216643299117588196436610494215590691686501938379420228267740057155632377905295482288749573820427 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanH0) + (((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G000082E2AtanUp - q11EdgeS005G000082E2AtanDown)) = N3.frac (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G000082E2AtanSeries.lo = N3.frac (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b62a2b509c6c085c
  have hBridge53 : q11EdgeS005G000082E2AtanSeries.hi = N3.frac (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de26fa058c7a275d
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanH0) - (((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) / (13 : Rat))) = q11EdgeS005G000082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G000082E2AtanDown * q11EdgeS005G000082E2AtanH0) + (((-q11EdgeS005G000082E2AtanDown) * q11EdgeS005G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G000082E2AtanUp - q11EdgeS005G000082E2AtanDown)) = q11EdgeS005G000082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4f5fdb57e2cf30b5 : q11EdgeS005G000082E2AtanShifted.lo = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a07520fb1654aa70 : q11EdgeS005G000082E2AtanShifted.hi = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanShifted_exact : atanS q11EdgeS005G000082E2AtanReduced = q11EdgeS005G000082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082E2AtanReduced q11EdgeS005G000082E2AtanRatio q11EdgeS005G000082E2AtanIndex q11EdgeS005G000082E2AtanSeries q11EdgeS005G000082E2AtanShifted
    q11EdgeS005G000082E2AtanIndex_exact q11EdgeS005G000082E2AtanRatio_exact q11EdgeS005G000082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082E2AtanSeries.lo = N3.frac (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b62a2b509c6c085c
  have hBridge9 : q11EdgeS005G000082E2AtanSeries.hi = N3.frac (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de26fa058c7a275d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-24493732659478177362638615433941948276648667183127238080325491121992972169300352994555470604115966800706794904657635919691723854923272863024156864688117 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G000082E2AtanSeries.lo) = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-24493732659243047486255966465689565742700730159074001135561281578048221255835068117447107068886656421014787482947316606234713195789625678695071727210507 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G000082E2AtanSeries.hi) = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082E2AtanShifted.lo = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f5fdb57e2cf30b5
  have hBridge21 : q11EdgeS005G000082E2AtanShifted.hi = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a07520fb1654aa70
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G000082E2AtanSeries.lo) = q11EdgeS005G000082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G000082E2AtanSeries.hi) = q11EdgeS005G000082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6d3c02612ed87ae8 : q11EdgeS005G000082E2AtanPositive.lo = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c429aff3ede600be : q11EdgeS005G000082E2AtanPositive.hi = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E2AtanPositive_exact : atanP q11EdgeS005G000082E2AtanMagnitude = q11EdgeS005G000082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082E2AtanMagnitude q11EdgeS005G000082E2AtanReduced q11EdgeS005G000082E2AtanShifted q11EdgeS005G000082E2AtanPositive
    q11EdgeS005G000082E2AtanReduced_exact q11EdgeS005G000082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E2AtanMagnitude = N3.frac (189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (189282152595288074039 : Int) * 1 ≤ (1 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082E2AtanShifted.lo = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f5fdb57e2cf30b5
  have hBridge10 : q11EdgeS005G000082E2AtanShifted.hi = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a07520fb1654aa70
  have hBridge11 : q11EdgeS005G000082E2AtanPositive.lo = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d3c02612ed87ae8
  have hBridge12 : q11EdgeS005G000082E2AtanPositive.hi = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c429aff3ede600be
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082E2AtanShifted.lo = q11EdgeS005G000082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082E2AtanShifted.hi = q11EdgeS005G000082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082E2AtanValue_exact : atanI q11EdgeS005G000082E2AtanArgument = q11EdgeS005G000082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082E2AtanArgument q11EdgeS005G000082E2AtanMagnitude q11EdgeS005G000082E2AtanPositive q11EdgeS005G000082E2AtanValue
    q11EdgeS005G000082E2AtanMagnitude_exact q11EdgeS005G000082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E2AtanArgument = N3.frac (-189282152595288074039) (490973901787500000000) := by simp only [q11EdgeS005G000082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-189282152595288074039 : Int) * 1 < (0 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082E2AtanPositive.lo = N3.frac (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d3c02612ed87ae8
  have hBridge10 : q11EdgeS005G000082E2AtanPositive.hi = N3.frac (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c429aff3ede600be
  have hBridge11 : (-q11EdgeS005G000082E2AtanPositive.hi) = N3.frac (-1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-404581790128 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (-1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2827479980738760993117766200761015120943915362888631709762044879669921755977633982941127810088608244827915243742442632871589969212184512816067804391560435814937657344 rfl
  have hInt14 : (-1796629503916363664285816364917870990029277812172625409776002552604042495452334912127945806914751864244800596343431413234885446670383066650607700260426610321527222881 : Int) * 1099511627776 < ((-404581790128 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2055129861239845606277513216462359054141001419623299730878605302494136229270155682278288454234134666314251565714632413250821630248702320920801674008439564185062342655 rfl
  have hBridge15 : (rdn (-q11EdgeS005G000082E2AtanPositive.hi)) = N3.frac (-404581790128) 1099511627776 := root129_rdn_cert (-404581790128 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G000082E2AtanPositive.lo) = N3.frac (-8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-404581790126 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14379505246424455897778540102734604069067795108404770393574058413509344393858133408476734845979316436090861276412122605007559918071181380357746998990562344384868646911 rfl
  have hInt19 : (-8983147519559394588992077893244797139970845061232870607314031696416388580416777729377235281281077656328767619363904317971464253620039886885085407702486965522447860763 : Int) * 1099511627776 ≤ (-404581790126 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10033543963468577099197856983382266806356788804154886809629192497310945532380814917620346475634398119619972770873252625604498079233252788326600393009437655615131353088 rfl
  have hBridge20 : (rup (-q11EdgeS005G000082E2AtanPositive.lo)) = N3.frac (-404581790126) 1099511627776 := root129_rup_cert (-404581790126 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G000082E2AtanValue.lo = N3.frac (-25286361883) (68719476736) := by simp only [q11EdgeS005G000082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G000082E2AtanValue.hi = N3.frac (-202290895063) (549755813888) := by simp only [q11EdgeS005G000082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-404581790128 : Int) * 68719476736 = (-25286361883 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G000082E2AtanPositive.hi)) = q11EdgeS005G000082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-404581790126 : Int) * 549755813888 = (-202290895063 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G000082E2AtanPositive.lo)) = q11EdgeS005G000082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G000082E2 : EV := ⟨⟨((-40657650829 : Rat) / 1099511627776), ((-20328825411 : Rat) / 549755813888)⟩, ⟨((297596488509 : Rat) / 2199023255552), ((74399122133 : Rat) / 549755813888)⟩, ⟨((-25286361883 : Rat) / 68719476736), ((-202290895063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G000082E2AtU_exact : edge q11EdgeS005G000082E2U q11EdgeS005G000082Y = q11EdgeS005G000082E2 := by
  refine q11Edge082_exact q11EdgeS005G000082E2U q11EdgeS005G000082Y q11EdgeS005G000082E2LogArgument q11EdgeS005G000082E2AtanArgument q11EdgeS005G000082E2LogValue q11EdgeS005G000082E2AtanValue q11EdgeS005G000082E2
    q11EdgeS005G000082E2LogArgument_exact q11EdgeS005G000082E2AtanArgument_exact q11EdgeS005G000082E2LogValue_exact q11EdgeS005G000082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E2U = N3.frac (-189282152595288074039) (459594294761086445000) := by simp only [q11EdgeS005G000082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (459594294761086445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-189282152595288074039 : Int) * 1 < (0 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G000082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082E2LogValue.lo = N3.frac (297596488509) (1099511627776) := by simp only [q11EdgeS005G000082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082E2LogValue.hi = N3.frac (74399122133) (274877906944) := by simp only [q11EdgeS005G000082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (297596488509 : Int) * (2199023255552 : Int) = (297596488509 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) = N3.frac (297596488509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (74399122133 : Int) * (549755813888 : Int) = (74399122133 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) = N3.frac (74399122133) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082E2AtanValue.lo = N3.frac (-25286361883) (68719476736) := by simp only [q11EdgeS005G000082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082E2AtanValue.hi = N3.frac (-202290895063) (549755813888) := by simp only [q11EdgeS005G000082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((74399122133 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-475356691755 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) - (1 : Rat)) = N3.frac (-475356691755) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (50532927114932490616419909632000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-189282152595288074039 : Int) * (-475356691755 : Int) * (50532927114932490616419909632000 : Int) = (17995307573192245255276908169689 : Int) * 459594294761086445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) - (1 : Rat))) = N3.frac (17995307573192245255276908169689) (50532927114932490616419909632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (197394246542705041470390272 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (-25286361883 : Int) * (197394246542705041470390272 : Int) = (-77593398473170159786640625 : Int) * 91918858952217289 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.lo) = N3.frac (-77593398473170159786640625) (197394246542705041470390272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (50532927114932490616419909632000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (197394246542705041470390272 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (50532927114932490616419909632000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17995307573192245255276908169689 : Int) * 197394246542705041470390272 + (-77593398473170159786640625 : Int) * 50532927114932490616419909632000) * (50532927114932490616419909632000 : Int) = (-1868602435939315650103091830311 : Int) * 50532927114932490616419909632000 * 197394246542705041470390272 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.lo)) = N3.frac (-1868602435939315650103091830311) (50532927114932490616419909632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((297596488509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1901426767043 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1901426767043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-189282152595288074039 : Int) * (-1901426767043 : Int) * (1010658542298649812328398192640000 : Int) = (359906151468198394615229789096677 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) - (1 : Rat))) = N3.frac (359906151468198394615229789096677) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (-202290895063 : Int) * (1579153972341640331763122176 : Int) = (-620747187782292691406953125 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.hi) = N3.frac (-620747187782292691406953125) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((359906151468198394615229789096677 : Int) * 1579153972341640331763122176 + (-620747187782292691406953125 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (-37372048712468927885220210903323 : Int) * 1010658542298649812328398192640000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.hi)) = N3.frac (-37372048712468927885220210903323) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (50532927114932490616419909632000 : Nat) := by decide +kernel
  have hInt79 : (-40657650829 : Int) * 50532927114932490616419909632000 ≤ (-1868602435939315650103091830311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1868602435939315650103091830311 : Int) * 1099511627776 < ((-40657650829 : Int)+1) * 50532927114932490616419909632000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.lo))) = N3.frac (-40657650829) 1099511627776 := root129_rdn_cert (-40657650829 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt83 : ((-40657650822 : Int)-1) * 1010658542298649812328398192640000 < (-37372048712468927885220210903323 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-37372048712468927885220210903323 : Int) * 1099511627776 ≤ (-40657650822 : Int) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.hi))) = N3.frac (-40657650822) 1099511627776 := root129_rup_cert (-40657650822 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082E2.g.lo = N3.frac (-40657650829) (1099511627776) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-40657650829 : Int) * 1099511627776 = (-40657650829 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.lo))) = q11EdgeS005G000082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082E2.g.hi = N3.frac (-20328825411) (549755813888) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-40657650822 : Int) * 549755813888 = (-20328825411 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E2AtanValue.hi))) = q11EdgeS005G000082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082E2.l.lo = N3.frac (297596488509) (2199023255552) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (297596488509 : Int) * 2199023255552 = (297596488509 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.lo) = q11EdgeS005G000082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082E2.l.hi = N3.frac (74399122133) (549755813888) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (74399122133 : Int) * 549755813888 = (74399122133 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E2LogValue.hi) = q11EdgeS005G000082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082E2.a.lo = N3.frac (-25286361883) (68719476736) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-25286361883 : Int) * 68719476736 = (-25286361883 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082E2AtanValue.lo = q11EdgeS005G000082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082E2.a.hi = N3.frac (-202290895063) (549755813888) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-202290895063 : Int) * 549755813888 = (-202290895063 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082E2AtanValue.hi = q11EdgeS005G000082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082E2_exact : edge (q11EdgeS005G000082X - 2) q11EdgeS005G000082Y = q11EdgeS005G000082E2 := by
  rw [q11EdgeS005G000082E2U_exact]
  exact q11EdgeS005G000082E2AtU_exact

end Li2Lean.P0.Q11Data
end
