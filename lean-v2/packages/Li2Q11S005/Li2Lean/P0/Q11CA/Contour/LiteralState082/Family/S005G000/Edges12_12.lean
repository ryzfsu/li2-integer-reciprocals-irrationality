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

def q11EdgeS005G000082F03U : Rat := ((2338486468590687373461 : Rat) / 459594294761086445000)
def q11EdgeS005G000082F03LogArgument : Rat := ((5709574336018185579358089474662254887118521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082F03AtanArgument : Rat := ((779495489530229124487 : Rat) / 163657967262500000000)
theorem q11EdgeS005G000082F03U_exact : q11EdgeS005G000082X + frequencyEdge 3 = q11EdgeS005G000082F03U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 2 + (7 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (2338486468590687373461 : Int) * 459594294761086445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X + frequencyEdge 3) = N3.frac (2338486468590687373461) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082F03U = N3.frac (2338486468590687373461) (459594294761086445000) := by simp only [q11EdgeS005G000082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2338486468590687373461 : Int) * 459594294761086445000 = (2338486468590687373461 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X + frequencyEdge 3) = q11EdgeS005G000082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082F03LogArgument_exact : q11EdgeS005G000082F03U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082F03LogArgument := by
  have hBridge1 : q11EdgeS005G000082F03U = N3.frac (2338486468590687373461) (459594294761086445000) := by simp only [q11EdgeS005G000082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2338486468590687373461 : Int) * (2338486468590687373461 : Int) * (211226915776940411304742236762738025000000 : Int) = (5468518963781743883662933224662254887118521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03U * q11EdgeS005G000082F03U) = N3.frac (5468518963781743883662933224662254887118521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03U ^ 2) = (q11EdgeS005G000082F03U * q11EdgeS005G000082F03U) := pow_two q11EdgeS005G000082F03U
  have hBridge8 : (q11EdgeS005G000082F03U ^ 2) = N3.frac (5468518963781743883662933224662254887118521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5468518963781743883662933224662254887118521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (5709574336018185579358089474662254887118521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082F03U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (5709574336018185579358089474662254887118521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082F03LogArgument = N3.frac (5709574336018185579358089474662254887118521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5709574336018185579358089474662254887118521 : Int) * 211226915776940411304742236762738025000000 = (5709574336018185579358089474662254887118521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082F03U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082F03AtanArgument_exact : q11EdgeS005G000082F03U / q11EdgeS005G000082Y = q11EdgeS005G000082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G000082F03U = N3.frac (2338486468590687373461) (459594294761086445000) := by simp only [q11EdgeS005G000082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2338486468590687373461 : Int) * 91918858952217289 * (163657967262500000000 : Int) = (779495489530229124487 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03U / q11EdgeS005G000082Y) = N3.frac (779495489530229124487) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082F03AtanArgument = N3.frac (779495489530229124487) (163657967262500000000) := by simp only [q11EdgeS005G000082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (779495489530229124487 : Int) * 163657967262500000000 = (779495489530229124487 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F03U / q11EdgeS005G000082Y) = q11EdgeS005G000082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082F03LogK : Int := 5
def q11EdgeS005G000082F03LogDown : Rat := ((928761752055 : Rat) / 1099511627776)
def q11EdgeS005G000082F03LogUp : Rat := ((116095219007 : Rat) / 137438953472)
def q11EdgeS005G000082F03LogY : Rat := ((-170749875721 : Rat) / 2028273379831)
theorem q11EdgeS005G000082F03LogK_exact : logRed q11EdgeS005G000082F03LogArgument = q11EdgeS005G000082F03LogK := by
  have hBridge1 : q11EdgeS005G000082F03LogArgument = N3.frac (5709574336018185579358089474662254887118521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (96864858077689226169880383639402385623881 : Int) * 5709574336018185579358089474662254887118521 + (-2618307925901152353689029816101353784684839 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082F03LogArgument.num = (5709574336018185579358089474662254887118521 : Int) ∧ q11EdgeS005G000082F03LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (96864858077689226169880383639402385623881) (-2618307925901152353689029816101353784684839) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5709574336018185579358089474662254887118521 := by decide +kernel
  have hInt6 : (5709574336018185579358089474662254887118521 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5709574336018185579358089474662254887118521 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5709574336018185579358089474662254887118521 : Int) * 1 * (6759261304862093161751751576407616800000000 : Int) = (5709574336018185579358089474662254887118521 : Int) * 211226915776940411304742236762738025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F03LogArgument / pow2z (5 : Int)) = N3.frac (5709574336018185579358089474662254887118521) (6759261304862093161751751576407616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5709574336018185579358089474662254887118521 : Int) * 3 ≤ (4 : Int) * 6759261304862093161751751576407616800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6759261304862093161751751576407616800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6759261304862093161751751576407616800000000 ≤ (5709574336018185579358089474662254887118521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 137 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5709574336018185579358089474662254887118521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G000082F03LogDown_exact : rdn (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK) = q11EdgeS005G000082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogArgument = N3.frac (5709574336018185579358089474662254887118521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6759261304862093161751751576407616800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5709574336018185579358089474662254887118521 : Int) * 1 * (6759261304862093161751751576407616800000000 : Int) = (5709574336018185579358089474662254887118521 : Int) * 211226915776940411304742236762738025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK) = N3.frac (5709574336018185579358089474662254887118521) (6759261304862093161751751576407616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6759261304862093161751751576407616800000000 : Nat) := by decide +kernel
  have hInt17 : (928761752055 : Int) * 6759261304862093161751751576407616800000000 ≤ (5709574336018185579358089474662254887118521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5709574336018185579358089474662254887118521 : Int) * 1099511627776 < ((928761752055 : Int)+1) * 6759261304862093161751751576407616800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK)) = N3.frac (928761752055) 1099511627776 := root129_rdn_cert (928761752055 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F03LogDown = N3.frac (928761752055) (1099511627776) := by simp only [q11EdgeS005G000082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (928761752055 : Int) * 1099511627776 = (928761752055 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK)) = q11EdgeS005G000082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F03LogUp_exact : rup (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK) = q11EdgeS005G000082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogArgument = N3.frac (5709574336018185579358089474662254887118521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6759261304862093161751751576407616800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5709574336018185579358089474662254887118521 : Int) * 1 * (6759261304862093161751751576407616800000000 : Int) = (5709574336018185579358089474662254887118521 : Int) * 211226915776940411304742236762738025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK) = N3.frac (5709574336018185579358089474662254887118521) (6759261304862093161751751576407616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6759261304862093161751751576407616800000000 : Nat) := by decide +kernel
  have hInt17 : ((928761752056 : Int)-1) * 6759261304862093161751751576407616800000000 < (5709574336018185579358089474662254887118521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5709574336018185579358089474662254887118521 : Int) * 1099511627776 ≤ (928761752056 : Int) * 6759261304862093161751751576407616800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK)) = N3.frac (928761752056) 1099511627776 := root129_rup_cert (928761752056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F03LogUp = N3.frac (116095219007) (137438953472) := by simp only [q11EdgeS005G000082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (928761752056 : Int) * 137438953472 = (116095219007 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082F03LogArgument / pow2z q11EdgeS005G000082F03LogK)) = q11EdgeS005G000082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F03LogY_exact : logCoordinate q11EdgeS005G000082F03LogDown = q11EdgeS005G000082F03LogY := by
  have hBridge1 : q11EdgeS005G000082F03LogDown = N3.frac (928761752055) (1099511627776) := by simp only [q11EdgeS005G000082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((928761752055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-170749875721 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082F03LogDown - (1 : Rat)) = N3.frac (-170749875721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((928761752055 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2028273379831 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F03LogDown + (1 : Rat)) = N3.frac (2028273379831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-170749875721 : Int) * 1099511627776 * (2028273379831 : Int) = (-170749875721 : Int) * 1099511627776 * (2028273379831 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082F03LogDown - (1 : Rat)) / (q11EdgeS005G000082F03LogDown + (1 : Rat))) = N3.frac (-170749875721) (2028273379831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082F03LogDown = ((q11EdgeS005G000082F03LogDown - (1 : Rat)) / (q11EdgeS005G000082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082F03LogDown = N3.frac (-170749875721) (2028273379831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-170749875721 : Int) * 2028273379831 = (-170749875721 : Int) * 2028273379831 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082F03LogDown = q11EdgeS005G000082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082F03LogH0 : Rat := ((4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788 : Rat) / 4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465)
def q11EdgeS005G000082F03LogH1 : Rat := ((332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803 : Rat) / 992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065)
def q11EdgeS005G000082F03LogH2 : Rat := ((48495031802665139944148359083384396082510925651686228079065964618572586520928 : Rat) / 241247145632300935267733001039007857787187119379720093846506102728055649596665)
def q11EdgeS005G000082F03LogH3 : Rat := ((1684776506885555553236608364287670790782528800871759 : Rat) / 11728411570313862718479300036855178544452949369149653)
def q11EdgeS005G000082F03LogH4 : Rat := ((45515221617170380480902740 : Rat) / 407275397429775731761267539)
def q11EdgeS005G000082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F03LogP1 : Rat := ((29155520058736945269841 : Rat) / 4113892903331067997588561)
def q11EdgeS005G000082F03LogP2 : Rat := ((850044349895412368557538084272297024304165281 : Rat) / 16924114820077723980489610442792465432111038050721)
def q11EdgeS005G000082F03LogP3 : Rat := ((24783485094191701676471082231174454073282486471839440716266808590321 : Rat) / 69623995853477903396171140270997938755320957973945193029294690542007402481)
def q11EdgeS005G000082F03LogP4 : Rat := ((722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961 : Rat) / 286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841)
def q11EdgeS005G000082F03LogP5 : Rat := ((21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201 : Rat) / 1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801)
def q11EdgeS005G000082F03LogP6 : Rat := ((614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041 : Rat) / 4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361)
theorem q11EdgeS005G000082F03LogH6_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 6 0 = q11EdgeS005G000082F03LogH6 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082F03LogH5_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 5 1 = q11EdgeS005G000082F03LogH5 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29155520058736945269841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4113892903331067997588561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH6)) = q11EdgeS005G000082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 5 0 q11EdgeS005G000082F03LogH6 q11EdgeS005G000082F03LogH5 q11EdgeS005G000082F03LogH6_exact hBridge32
theorem q11EdgeS005G000082F03LogH4_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 4 2 = q11EdgeS005G000082F03LogH4 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH4 = N3.frac (45515221617170380480902740) (407275397429775731761267539) := by simp only [q11EdgeS005G000082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45252821936641747973474171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29155520058736945269841 : Int) * (1 : Int) * (45252821936641747973474171 : Int) = (29155520058736945269841 : Int) * 4113892903331067997588561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH5) = N3.frac (29155520058736945269841) (45252821936641747973474171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45252821936641747973474171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (407275397429775731761267539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45252821936641747973474171 + (29155520058736945269841 : Int) * 9) * (407275397429775731761267539 : Int) = (45515221617170380480902740 : Int) * 9 * 45252821936641747973474171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH5)) = N3.frac (45515221617170380480902740) (407275397429775731761267539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407275397429775731761267539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (407275397429775731761267539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45515221617170380480902740 : Int) * 407275397429775731761267539 = (45515221617170380480902740 : Int) * 407275397429775731761267539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH5)) = q11EdgeS005G000082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 4 1 q11EdgeS005G000082F03LogH5 q11EdgeS005G000082F03LogH4 q11EdgeS005G000082F03LogH5_exact hBridge32
theorem q11EdgeS005G000082F03LogH3_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 3 3 = q11EdgeS005G000082F03LogH3 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH3 = N3.frac (1684776506885555553236608364287670790782528800871759) (11728411570313862718479300036855178544452949369149653) := by simp only [q11EdgeS005G000082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F03LogH4 = N3.frac (45515221617170380480902740) (407275397429775731761267539) := by simp only [q11EdgeS005G000082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (407275397429775731761267539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1675487367187694674068471433836454077778992767021379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29155520058736945269841 : Int) * (45515221617170380480902740 : Int) * (1675487367187694674068471433836454077778992767021379 : Int) = (1327019956837268452590990064459530429076576264340 : Int) * 4113892903331067997588561 * 407275397429775731761267539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH4) = N3.frac (1327019956837268452590990064459530429076576264340) (1675487367187694674068471433836454077778992767021379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1675487367187694674068471433836454077778992767021379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11728411570313862718479300036855178544452949369149653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1675487367187694674068471433836454077778992767021379 + (1327019956837268452590990064459530429076576264340 : Int) * 7) * (11728411570313862718479300036855178544452949369149653 : Int) = (1684776506885555553236608364287670790782528800871759 : Int) * 7 * 1675487367187694674068471433836454077778992767021379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH4)) = N3.frac (1684776506885555553236608364287670790782528800871759) (11728411570313862718479300036855178544452949369149653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11728411570313862718479300036855178544452949369149653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11728411570313862718479300036855178544452949369149653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1684776506885555553236608364287670790782528800871759 : Int) * 11728411570313862718479300036855178544452949369149653 = (1684776506885555553236608364287670790782528800871759 : Int) * 11728411570313862718479300036855178544452949369149653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH4)) = q11EdgeS005G000082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 3 2 q11EdgeS005G000082F03LogH4 q11EdgeS005G000082F03LogH3 q11EdgeS005G000082F03LogH4_exact hBridge32
theorem q11EdgeS005G000082F03LogH2_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 2 4 = q11EdgeS005G000082F03LogH2 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH2 = N3.frac (48495031802665139944148359083384396082510925651686228079065964618572586520928) (241247145632300935267733001039007857787187119379720093846506102728055649596665) := by simp only [q11EdgeS005G000082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F03LogH3 = N3.frac (1684776506885555553236608364287670790782528800871759) (11728411570313862718479300036855178544452949369149653) := by simp only [q11EdgeS005G000082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11728411570313862718479300036855178544452949369149653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48249429126460187053546600207801571557437423875944018769301220545611129919333 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29155520058736945269841 : Int) * (1684776506885555553236608364287670790782528800871759 : Int) * (48249429126460187053546600207801571557437423875944018769301220545611129919333 : Int) = (49120535240990578120351775116564905014700355148441861952948814592291320319 : Int) * 4113892903331067997588561 * 11728411570313862718479300036855178544452949369149653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH3) = N3.frac (49120535240990578120351775116564905014700355148441861952948814592291320319) (48249429126460187053546600207801571557437423875944018769301220545611129919333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48249429126460187053546600207801571557437423875944018769301220545611129919333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (241247145632300935267733001039007857787187119379720093846506102728055649596665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48249429126460187053546600207801571557437423875944018769301220545611129919333 + (49120535240990578120351775116564905014700355148441861952948814592291320319 : Int) * 5) * (241247145632300935267733001039007857787187119379720093846506102728055649596665 : Int) = (48495031802665139944148359083384396082510925651686228079065964618572586520928 : Int) * 5 * 48249429126460187053546600207801571557437423875944018769301220545611129919333 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH3)) = N3.frac (48495031802665139944148359083384396082510925651686228079065964618572586520928) (241247145632300935267733001039007857787187119379720093846506102728055649596665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241247145632300935267733001039007857787187119379720093846506102728055649596665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (241247145632300935267733001039007857787187119379720093846506102728055649596665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48495031802665139944148359083384396082510925651686228079065964618572586520928 : Int) * 241247145632300935267733001039007857787187119379720093846506102728055649596665 = (48495031802665139944148359083384396082510925651686228079065964618572586520928 : Int) * 241247145632300935267733001039007857787187119379720093846506102728055649596665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH3)) = q11EdgeS005G000082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 2 3 q11EdgeS005G000082F03LogH3 q11EdgeS005G000082F03LogH2 q11EdgeS005G000082F03LogH3_exact hBridge32
theorem q11EdgeS005G000082F03LogH1_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 1 5 = q11EdgeS005G000082F03LogH1 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH1 = N3.frac (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803) (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065) := by simp only [q11EdgeS005G000082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F03LogH2 = N3.frac (48495031802665139944148359083384396082510925651686228079065964618572586520928) (241247145632300935267733001039007857787187119379720093846506102728055649596665) := by simp only [q11EdgeS005G000082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (241247145632300935267733001039007857787187119379720093846506102728055649596665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29155520058736945269841 : Int) * (48495031802665139944148359083384396082510925651686228079065964618572586520928 : Int) * (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) = (1413897872471689569796757421202504694661505993032439381686783137470302104018929674187734604353732448 : Int) * 4113892903331067997588561 * 241247145632300935267733001039007857787187119379720093846506102728055649596665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH2) = N3.frac (1413897872471689569796757421202504694661505993032439381686783137470302104018929674187734604353732448) (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 + (1413897872471689569796757421202504694661505993032439381686783137470302104018929674187734604353732448 : Int) * 3) * (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) = (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803 : Int) * 3 * 992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH2)) = N3.frac (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803) (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803 : Int) * 992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 = (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803 : Int) * 992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH2)) = q11EdgeS005G000082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 1 4 q11EdgeS005G000082F03LogH2 q11EdgeS005G000082F03LogH1 q11EdgeS005G000082F03LogH2_exact hBridge32
theorem q11EdgeS005G000082F03LogH0_exact : hsum (q11EdgeS005G000082F03LogY ^ 2) 0 6 = q11EdgeS005G000082F03LogH0 := by
  have hBridge1 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge8 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F03LogH0 = N3.frac (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788) (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465) := by simp only [q11EdgeS005G000082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F03LogH1 = N3.frac (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803) (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065) := by simp only [q11EdgeS005G000082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29155520058736945269841 : Int) * (332235537994338181098673766852560420180940781965908656670341409610403407069892947645095701475109648803 : Int) * (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) = (9686499892219187337655626845468212124202715018029254258359082563056793074984737892483319615136437490649046052456189577650323 : Int) * 4113892903331067997588561 * 992464920365599474586631028294073746458837827918628651865963879418799314897622053912723900612267749065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH1) = N3.frac (9686499892219187337655626845468212124202715018029254258359082563056793074984737892483319615136437490649046052456189577650323) (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 + (9686499892219187337655626845468212124202715018029254258359082563056793074984737892483319615136437490649046052456189577650323 : Int) * 1) * (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) = (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788 : Int) * 1 * 4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH1)) = N3.frac (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788) (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788 : Int) * 4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 = (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788 : Int) * 4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F03LogY ^ 2) * q11EdgeS005G000082F03LogH1)) = q11EdgeS005G000082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 0 5 q11EdgeS005G000082F03LogH1 q11EdgeS005G000082F03LogH0 q11EdgeS005G000082F03LogH1_exact hBridge32
theorem q11EdgeS005G000082F03LogP0_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F03LogP0 := by
  have hBridge1 : q11EdgeS005G000082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082F03LogP1_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F03LogP1 := by
  have hBridge1 : q11EdgeS005G000082F03LogP1 = N3.frac (29155520058736945269841) (4113892903331067997588561) := by simp only [q11EdgeS005G000082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge10 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29155520058736945269841 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 1 * 4113892903331067997588561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogP0 * (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29155520058736945269841 : Int) * 4113892903331067997588561 = (29155520058736945269841 : Int) * 4113892903331067997588561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F03LogP0 * (q11EdgeS005G000082F03LogY ^ 2)) = q11EdgeS005G000082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 0 q11EdgeS005G000082F03LogP0 q11EdgeS005G000082F03LogP1 q11EdgeS005G000082F03LogP0_exact hBridge19
theorem q11EdgeS005G000082F03LogP2_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F03LogP2 := by
  have hBridge1 : q11EdgeS005G000082F03LogP2 = N3.frac (850044349895412368557538084272297024304165281) (16924114820077723980489610442792465432111038050721) := by simp only [q11EdgeS005G000082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F03LogP1 = N3.frac (29155520058736945269841) (4113892903331067997588561) := by simp only [q11EdgeS005G000082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge10 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge9.trans hBridge8
  have hInt11 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16924114820077723980489610442792465432111038050721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29155520058736945269841 : Int) * (29155520058736945269841 : Int) * (16924114820077723980489610442792465432111038050721 : Int) = (850044349895412368557538084272297024304165281 : Int) * 4113892903331067997588561 * 4113892903331067997588561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogP1 * (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (850044349895412368557538084272297024304165281) (16924114820077723980489610442792465432111038050721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16924114820077723980489610442792465432111038050721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16924114820077723980489610442792465432111038050721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (850044349895412368557538084272297024304165281 : Int) * 16924114820077723980489610442792465432111038050721 = (850044349895412368557538084272297024304165281 : Int) * 16924114820077723980489610442792465432111038050721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F03LogP1 * (q11EdgeS005G000082F03LogY ^ 2)) = q11EdgeS005G000082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 1 q11EdgeS005G000082F03LogP1 q11EdgeS005G000082F03LogP2 q11EdgeS005G000082F03LogP1_exact hBridge19
theorem q11EdgeS005G000082F03LogP3_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F03LogP3 := by
  have hBridge1 : q11EdgeS005G000082F03LogP3 = N3.frac (24783485094191701676471082231174454073282486471839440716266808590321) (69623995853477903396171140270997938755320957973945193029294690542007402481) := by simp only [q11EdgeS005G000082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F03LogP2 = N3.frac (850044349895412368557538084272297024304165281) (16924114820077723980489610442792465432111038050721) := by simp only [q11EdgeS005G000082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge10 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge9.trans hBridge8
  have hInt11 : (16924114820077723980489610442792465432111038050721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69623995853477903396171140270997938755320957973945193029294690542007402481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850044349895412368557538084272297024304165281 : Int) * (29155520058736945269841 : Int) * (69623995853477903396171140270997938755320957973945193029294690542007402481 : Int) = (24783485094191701676471082231174454073282486471839440716266808590321 : Int) * 16924114820077723980489610442792465432111038050721 * 4113892903331067997588561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogP2 * (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (24783485094191701676471082231174454073282486471839440716266808590321) (69623995853477903396171140270997938755320957973945193029294690542007402481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69623995853477903396171140270997938755320957973945193029294690542007402481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (69623995853477903396171140270997938755320957973945193029294690542007402481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24783485094191701676471082231174454073282486471839440716266808590321 : Int) * 69623995853477903396171140270997938755320957973945193029294690542007402481 = (24783485094191701676471082231174454073282486471839440716266808590321 : Int) * 69623995853477903396171140270997938755320957973945193029294690542007402481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F03LogP2 * (q11EdgeS005G000082F03LogY ^ 2)) = q11EdgeS005G000082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 2 q11EdgeS005G000082F03LogP2 q11EdgeS005G000082F03LogP3 q11EdgeS005G000082F03LogP2_exact hBridge19
theorem q11EdgeS005G000082F03LogP4_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F03LogP4 := by
  have hBridge1 : q11EdgeS005G000082F03LogP4 = N3.frac (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961) (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841) := by simp only [q11EdgeS005G000082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F03LogP3 = N3.frac (24783485094191701676471082231174454073282486471839440716266808590321) (69623995853477903396171140270997938755320957973945193029294690542007402481) := by simp only [q11EdgeS005G000082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge10 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge9.trans hBridge8
  have hInt11 : (69623995853477903396171140270997938755320957973945193029294690542007402481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24783485094191701676471082231174454073282486471839440716266808590321 : Int) * (29155520058736945269841 : Int) * (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 : Int) = (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961 : Int) * 69623995853477903396171140270997938755320957973945193029294690542007402481 * 4113892903331067997588561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogP3 * (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961) (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961 : Int) * 286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 = (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961 : Int) * 286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F03LogP3 * (q11EdgeS005G000082F03LogY ^ 2)) = q11EdgeS005G000082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 3 q11EdgeS005G000082F03LogP3 q11EdgeS005G000082F03LogP4 q11EdgeS005G000082F03LogP3_exact hBridge19
theorem q11EdgeS005G000082F03LogP5_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F03LogP5 := by
  have hBridge1 : q11EdgeS005G000082F03LogP5 = N3.frac (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201) (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801) := by simp only [q11EdgeS005G000082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F03LogP4 = N3.frac (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961) (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841) := by simp only [q11EdgeS005G000082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge10 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge9.trans hBridge8
  have hInt11 : (286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (722575396789114249635844369541724142406273494629209489540227973421026385733364006165808961 : Int) * (29155520058736945269841 : Int) * (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 : Int) = (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201 : Int) * 286425662443174451540153254918924602152622749760065988994506170106435588715042439801651919368619841 * 4113892903331067997588561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogP4 * (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201) (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201 : Int) * 1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 = (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201 : Int) * 1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F03LogP4 * (q11EdgeS005G000082F03LogY ^ 2)) = q11EdgeS005G000082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 4 q11EdgeS005G000082F03LogP4 q11EdgeS005G000082F03LogP5 q11EdgeS005G000082F03LogP4_exact hBridge19
theorem q11EdgeS005G000082F03LogP6_exact : (q11EdgeS005G000082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F03LogP6 := by
  have hBridge1 : q11EdgeS005G000082F03LogP6 = N3.frac (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041) (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361) := by simp only [q11EdgeS005G000082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F03LogP5 = N3.frac (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201) (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801) := by simp only [q11EdgeS005G000082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge10 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge9.trans hBridge8
  have hInt11 : (1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21067061475034827822078701157609368066726761677329648076524826728479166839093754187319933726432178610552200845201 : Int) * (29155520058736945269841 : Int) * (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 : Int) = (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041 : Int) * 1178324500056875387504992761249503062739736158371308309763422114976345523331314435593239299611733476443562953729842739238801 * 4113892903331067997588561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F03LogP5 * (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041) (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041 : Int) * 4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 = (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041 : Int) * 4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F03LogP5 * (q11EdgeS005G000082F03LogY ^ 2)) = q11EdgeS005G000082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03LogY ^ 2) 5 q11EdgeS005G000082F03LogP5 q11EdgeS005G000082F03LogP6 q11EdgeS005G000082F03LogP5_exact hBridge19
def q11EdgeS005G000082F03LogPositive : QI := ⟨((1812526648313 : Rat) / 549755813888), ((906263324157 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082F03LogPositive_exact : logPos q11EdgeS005G000082F03LogArgument q11EdgeS005G000082F03LogK = q11EdgeS005G000082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082F03LogArgument q11EdgeS005G000082F03LogK q11EdgeS005G000082F03LogDown q11EdgeS005G000082F03LogUp q11EdgeS005G000082F03LogY q11EdgeS005G000082F03LogH0 q11EdgeS005G000082F03LogP6 q11EdgeS005G000082F03LogPositive
    q11EdgeS005G000082F03LogDown_exact q11EdgeS005G000082F03LogUp_exact q11EdgeS005G000082F03LogY_exact q11EdgeS005G000082F03LogH0_exact q11EdgeS005G000082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F03LogDown = N3.frac (928761752055) (1099511627776) := by simp only [q11EdgeS005G000082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F03LogUp = N3.frac (116095219007) (137438953472) := by simp only [q11EdgeS005G000082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F03LogY = N3.frac (-170749875721) (2028273379831) := by simp only [q11EdgeS005G000082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082F03LogH0 = N3.frac (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788) (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465) := by simp only [q11EdgeS005G000082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F03LogP6 = N3.frac (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041) (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361) := by simp only [q11EdgeS005G000082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (928761752055 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2028273379831 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-170749875721 : Int) * 1 < (0 : Int) * 2028273379831 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082F03LogY) = N3.frac (170749875721) (2028273379831) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-170749875721) (2028273379831))
  have hInt18 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-170749875721 : Int) * (4092580892589292405042455544574996324517388503774612547588616710956094031417989257223057492769792933367594680726361281040095788 : Int) * (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) = (-698807678787760928056328477964847998175375872322989231895683501630056834952211535074550168466079999435420825742726862746142709418935563148 : Int) * 2028273379831 * 4082894392697073217704799917729528112393185788756583293330257628393037238343004519330574173154656495876945634673905091462445465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0) = N3.frac (-698807678787760928056328477964847998175375872322989231895683501630056834952211535074550168466079999435420825742726862746142709418935563148) (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-698807678787760928056328477964847998175375872322989231895683501630056834952211535074550168466079999435420825742726862746142709418935563148 : Int) * (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) = (-1397615357575521856112656955929695996350751744645978463791367003260113669904423070149100336932159998870841651485453725492285418837871126296 : Int) * 1 * 8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) = N3.frac (-1397615357575521856112656955929695996350751744645978463791367003260113669904423070149100336932159998870841651485453725492285418837871126296) (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9832056828520254633051124700629884567705930046252908795974497810485377429943878333164279498384271735473293116712605018318870720611948723199921538670482072723991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (170749875721 : Int) * (614221133414022260118668503529482512760290017309173720251116499891213023663281257596710622731696280477217060738641208643541079214883041 : Int) * (9832056828520254633051124700629884567705930046252908795974497810485377429943878333164279498384271735473293116712605018318870720611948723199921538670482072723991 : Int) = (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * 2028273379831 * 4847500798605108285755536564268555477993462558796587848730293525284445154881907272450285684579842001460023310545715961524425626544276124200724955361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) = N3.frac (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561) (9832056828520254633051124700629884567705930046252908795974497810485377429943878333164279498384271735473293116712605018318870720611948723199921538670482072723991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2028273379831 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-170749875721 : Int) * (-170749875721 : Int) * (4113892903331067997588561 : Int) = (29155520058736945269841 : Int) * 2028273379831 * 2028273379831 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) = N3.frac (29155520058736945269841) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082F03LogY ^ 2) = (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogY) := pow_two q11EdgeS005G000082F03LogY
  have hBridge39 : (q11EdgeS005G000082F03LogY ^ 2) = N3.frac (29155520058736945269841) (4113892903331067997588561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4113892903331067997588561 - (29155520058736945269841 : Int) * 1) * (4113892903331067997588561 : Int) = (4084737383272331052318720 : Int) * 1 * 4113892903331067997588561 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2)) = N3.frac (4084737383272331052318720) (4113892903331067997588561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9832056828520254633051124700629884567705930046252908795974497810485377429943878333164279498384271735473293116712605018318870720611948723199921538670482072723991 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4113892903331067997588561 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9762376178873188503523238167702876356302049571516981978950151192799064672090314677572932613442696411726626858288691332329262247155517100360485620532702944952320 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4084737383272331052318720 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * 4113892903331067997588561 * (9762376178873188503523238167702876356302049571516981978950151192799064672090314677572932613442696411726626858288691332329262247155517100360485620532702944952320 : Int) = (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * 9832056828520254633051124700629884567705930046252908795974497810485377429943878333164279498384271735473293116712605018318870720611948723199921538670482072723991 * (4084737383272331052318720 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))) = N3.frac (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561) (9762376178873188503523238167702876356302049571516981978950151192799064672090314677572932613442696411726626858288691332329262247155517100360485620532702944952320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9762376178873188503523238167702876356302049571516981978950151192799064672090314677572932613442696411726626858288691332329262247155517100360485620532702944952320 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * (4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 : Int) = (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * 1 * 9762376178873188503523238167702876356302049571516981978950151192799064672090314677572932613442696411726626858288691332329262247155517100360485620532702944952320 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2)))) = N3.frac (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561) (4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G000082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G000082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G000082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((116095219007 : Int) * 1099511627776 - (928761752055 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082F03LogUp - q11EdgeS005G000082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (928761752055 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (928761752055 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (928761752055 : Int) = (1 : Int) * 1099511627776 * (928761752055 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F03LogUp - q11EdgeS005G000082F03LogDown) / q11EdgeS005G000082F03LogDown) = N3.frac (1) (928761752055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (225510889731970654431386801673936443830577345102042283713748492553658393925286269051934743370526287110885080426468769776805957909292445018327217834305438028398592 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1397615357575521856112656955929695996350751744645978463791367003260113669904423070149100336932159998870841651485453725492285418837871126296 : Int) * 4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 - (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * 8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415) * (225510889731970654431386801673936443830577345102042283713748492553658393925286269051934743370526287110885080426468769776805957909292445018327217834305438028398592 : Int) = (-38059277990166581588432525514245458222547562150782455540575552239552234912739095293777890636787462959000976679825581042382379254307807330825355458856437543731059 : Int) * 8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 * 4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) = N3.frac (-38059277990166581588432525514245458222547562150782455540575552239552234912739095293777890636787462959000976679825581042382379254307807330825355458856437543731059) (225510889731970654431386801673936443830577345102042283713748492553658393925286269051934743370526287110885080426468769776805957909292445018327217834305438028398592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (225510889731970654431386801673936443830577345102042283713748492553658393925286269051934743370526287110885080426468769776805957909292445018327217834305438028398592 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-38059277990166581588432525514245458222547562150782455540575552239552234912739095293777890636787462959000976679825581042382379254307807330825355458856437543731059 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 225510889731970654431386801673936443830577345102042283713748492553658393925286269051934743370526287110885080426468769776805957909292445018327217834305438028398592) * (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 : Int) = (70905867483733588968303220872595834138682330934675313147422332948504003033623246616901376671091847207108486547542397627121824689161368715801870733571495220797515532907451644157 : Int) * 225510889731970654431386801673936443830577345102042283713748492553658393925286269051934743370526287110885080426468769776805957909292445018327217834305438028398592 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogK : Rat) * L2.lo)) = N3.frac (70905867483733588968303220872595834138682330934675313147422332948504003033623246616901376671091847207108486547542397627121824689161368715801870733571495220797515532907451644157) (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1397615357575521856112656955929695996350751744645978463791367003260113669904423070149100336932159998870841651485453725492285418837871126296 : Int) * 4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 + (104878182195656061353990181689656188913262317119458351566077363267917133810441906885706925969837657419002771693063894838293870265299495504300547561 : Int) * 8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415) * (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 : Int) = (-190296389950784454221988234470881747648797189594634350512368571439337646821865698753069029022956118195206818401400325931389700752123744886064208927359200865682113 : Int) * 8281226009368730859015784997564880724232456577734832795314630519638716068681408082497931251758233358368151638713082865399853445904068416415 * 4881188089436594251761619083851438178151024785758490989475075596399532336045157338786466306721348205863313429144345666164631123577758550180242810266351472476160 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) = N3.frac (-190296389950784454221988234470881747648797189594634350512368571439337646821865698753069029022956118195206818401400325931389700752123744886064208927359200865682113) (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (928761752055 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-190296389950784454221988234470881747648797189594634350512368571439337646821865698753069029022956118195206818401400325931389700752123744886064208927359200865682113 : Int) * 928761752055 + (1 : Int) * 1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960) * (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 : Int) = (-190296389949570413650049306218482855845070389301131401965702376201248103138036902294388151367658115090303720211817735323475324272235349263208498924096090565903041 : Int) * 1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 * 928761752055 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogUp - q11EdgeS005G000082F03LogDown) / q11EdgeS005G000082F03LogDown)) = N3.frac (-190296389949570413650049306218482855845070389301131401965702376201248103138036902294388151367658115090303720211817735323475324272235349263208498924096090565903041) (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-190296389949570413650049306218482855845070389301131401965702376201248103138036902294388151367658115090303720211817735323475324272235349263208498924096090565903041 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960) * (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 : Int) = (70905867483757669136030712129234240923282628700304686446695629659931007438044142889338334252886802583371142411715778041440075326405887122390204384502250993926224075652233824003 : Int) * 1127554448659853272156934008369682219152886725510211418568742462768291969626431345259673716852631435554425402132343848884029789546462225091636089171527190141992960 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogUp - q11EdgeS005G000082F03LogDown) / q11EdgeS005G000082F03LogDown)) + ((q11EdgeS005G000082F03LogK : Rat) * L2.hi)) = N3.frac (70905867483757669136030712129234240923282628700304686446695629659931007438044142889338334252886802583371142411715778041440075326405887122390204384502250993926224075652233824003) (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3625053296626 : Int) * 21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 ≤ (70905867483733588968303220872595834138682330934675313147422332948504003033623246616901376671091847207108486547542397627121824689161368715801870733571495220797515532907451644157 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (70905867483733588968303220872595834138682330934675313147422332948504003033623246616901376671091847207108486547542397627121824689161368715801870733571495220797515532907451644157 : Int) * 1099511627776 < ((3625053296626 : Int)+1) * 21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogK : Rat) * L2.lo))) = N3.frac (3625053296626) 1099511627776 := root129_rdn_cert (3625053296626 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3625053296628 : Int)-1) * 21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 < (70905867483757669136030712129234240923282628700304686446695629659931007438044142889338334252886802583371142411715778041440075326405887122390204384502250993926224075652233824003 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (70905867483757669136030712129234240923282628700304686446695629659931007438044142889338334252886802583371142411715778041440075326405887122390204384502250993926224075652233824003 : Int) * 1099511627776 ≤ (3625053296628 : Int) * 21506394360730233615053825538056988127763494978145817157149171119085158722427966027444338166287068091476924936911465623550983229569668294747087272100967219200000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogUp - q11EdgeS005G000082F03LogDown) / q11EdgeS005G000082F03LogDown)) + ((q11EdgeS005G000082F03LogK : Rat) * L2.hi))) = N3.frac (3625053296628) 1099511627776 := root129_rup_cert (3625053296628 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082F03LogPositive.lo = N3.frac (1812526648313) (549755813888) := by simp only [q11EdgeS005G000082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082F03LogPositive.hi = N3.frac (906263324157) (274877906944) := by simp only [q11EdgeS005G000082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3625053296626 : Int) * 549755813888 = (1812526648313 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogK : Rat) * L2.lo))) = q11EdgeS005G000082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3625053296628 : Int) * 274877906944 = (906263324157 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082F03LogY * q11EdgeS005G000082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F03LogY) * q11EdgeS005G000082F03LogP6) / ((1 : Rat) - (q11EdgeS005G000082F03LogY ^ 2))))) + ((q11EdgeS005G000082F03LogUp - q11EdgeS005G000082F03LogDown) / q11EdgeS005G000082F03LogDown)) + ((q11EdgeS005G000082F03LogK : Rat) * L2.hi))) = q11EdgeS005G000082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082F03LogValue : QI := ⟨((1812526648313 : Rat) / 549755813888), ((906263324157 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082F03LogValue_exact : logI q11EdgeS005G000082F03LogArgument = q11EdgeS005G000082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082F03LogArgument q11EdgeS005G000082F03LogK q11EdgeS005G000082F03LogPositive q11EdgeS005G000082F03LogValue q11EdgeS005G000082F03LogK_exact q11EdgeS005G000082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F03LogArgument = N3.frac (5709574336018185579358089474662254887118521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (5709574336018185579358089474662254887118521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F03LogPositive.lo = N3.frac (1812526648313) (549755813888) := by simp only [q11EdgeS005G000082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082F03LogPositive.hi = N3.frac (906263324157) (274877906944) := by simp only [q11EdgeS005G000082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082F03LogValue.lo = N3.frac (1812526648313) (549755813888) := by simp only [q11EdgeS005G000082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082F03LogValue.hi = N3.frac (906263324157) (274877906944) := by simp only [q11EdgeS005G000082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1812526648313 : Int) * 549755813888 = (1812526648313 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F03LogPositive.lo = q11EdgeS005G000082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (906263324157 : Int) * 274877906944 = (906263324157 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082F03LogPositive.hi = q11EdgeS005G000082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082F03AtanMagnitude : Rat := ((779495489530229124487 : Rat) / 163657967262500000000)
def q11EdgeS005G000082F03AtanReduced : Rat := ((163657967262500000000 : Rat) / 779495489530229124487)
def q11EdgeS005G000082F03AtanRatio : Rat := ((-124863620480229124487 : Rat) / 3281639925383416497948)
def q11EdgeS005G000082F03AtanDown : Rat := ((-20917743221 : Rat) / 549755813888)
def q11EdgeS005G000082F03AtanUp : Rat := ((-41835486441 : Rat) / 1099511627776)
def q11EdgeS005G000082F03AtanIndex : Nat := 1
theorem q11EdgeS005G000082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082F03AtanArgument = q11EdgeS005G000082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082F03AtanArgument = N3.frac (779495489530229124487) (163657967262500000000) := by simp only [q11EdgeS005G000082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 163657967262500000000 ≤ (779495489530229124487 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082F03AtanMagnitude = N3.frac (779495489530229124487) (163657967262500000000) := by simp only [q11EdgeS005G000082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (779495489530229124487 : Int) * 163657967262500000000 = (779495489530229124487 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F03AtanArgument = q11EdgeS005G000082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082F03AtanMagnitude = q11EdgeS005G000082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G000082F03AtanMagnitude = N3.frac (779495489530229124487) (163657967262500000000) := by simp only [q11EdgeS005G000082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 163657967262500000000 < (779495489530229124487 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 163657967262500000000 * (779495489530229124487 : Int) = (163657967262500000000 : Int) * 1 * (779495489530229124487 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082F03AtanMagnitude) = N3.frac (163657967262500000000) (779495489530229124487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082F03AtanReduced = N3.frac (163657967262500000000) (779495489530229124487) := by simp only [q11EdgeS005G000082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (163657967262500000000 : Int) * 779495489530229124487 = (163657967262500000000 : Int) * 779495489530229124487 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082F03AtanMagnitude) = q11EdgeS005G000082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082F03AtanIndex_exact : atIdx q11EdgeS005G000082F03AtanReduced = q11EdgeS005G000082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G000082F03AtanReduced = N3.frac (163657967262500000000) (779495489530229124487) := by simp only [q11EdgeS005G000082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (779495489530229124487 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 779495489530229124487 ≤ (163657967262500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (779495489530229124487 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (163657967262500000000 : Int) * 8 < (3 : Int) * 779495489530229124487 := by decide +kernel
  have hBridge25 : q11EdgeS005G000082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G000082F03AtanIndex]
theorem q11EdgeS005G000082F03AtanRatio_exact : (q11EdgeS005G000082F03AtanReduced - (q11EdgeS005G000082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082F03AtanReduced * ((q11EdgeS005G000082F03AtanIndex : Rat) / 4)) = q11EdgeS005G000082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G000082F03AtanReduced = N3.frac (163657967262500000000) (779495489530229124487) := by simp only [q11EdgeS005G000082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G000082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G000082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3117981958120916497948 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((163657967262500000000 : Int) * 4 - (1 : Int) * 779495489530229124487) * (3117981958120916497948 : Int) = (-124863620480229124487 : Int) * 779495489530229124487 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082F03AtanReduced - ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-124863620480229124487) (3117981958120916497948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (163657967262500000000 : Int) * (1 : Int) * (779495489530229124487 : Int) = (40914491815625000000 : Int) * 779495489530229124487 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F03AtanReduced * ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (40914491815625000000) (779495489530229124487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 779495489530229124487 + (40914491815625000000 : Int) * 1) * (779495489530229124487 : Int) = (820409981345854124487 : Int) * 1 * 779495489530229124487 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082F03AtanReduced * ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (820409981345854124487) (779495489530229124487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3117981958120916497948 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (779495489530229124487 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3281639925383416497948 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (820409981345854124487 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-124863620480229124487 : Int) * 779495489530229124487 * (3281639925383416497948 : Int) = (-124863620480229124487 : Int) * 3117981958120916497948 * (820409981345854124487 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082F03AtanReduced - ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F03AtanReduced * ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-124863620480229124487) (3281639925383416497948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082F03AtanRatio = N3.frac (-124863620480229124487) (3281639925383416497948) := by simp only [q11EdgeS005G000082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3281639925383416497948 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3281639925383416497948 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-124863620480229124487 : Int) * 3281639925383416497948 = (-124863620480229124487 : Int) * 3281639925383416497948 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082F03AtanReduced - ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F03AtanReduced * ((q11EdgeS005G000082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082F03AtanDown_exact : rdn q11EdgeS005G000082F03AtanRatio = q11EdgeS005G000082F03AtanDown := by
  have hBridge1 : q11EdgeS005G000082F03AtanRatio = N3.frac (-124863620480229124487) (3281639925383416497948) := by simp only [q11EdgeS005G000082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3281639925383416497948 : Nat) := by decide +kernel
  have hInt3 : (-41835486442 : Int) * 3281639925383416497948 ≤ (-124863620480229124487 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-124863620480229124487 : Int) * 1099511627776 < ((-41835486442 : Int)+1) * 3281639925383416497948 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082F03AtanRatio) = N3.frac (-41835486442) 1099511627776 := root129_rdn_cert (-41835486442 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-41835486442 : Int) * 549755813888 = (-20917743221 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082F03AtanRatio) = q11EdgeS005G000082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082F03AtanUp_exact : rup q11EdgeS005G000082F03AtanRatio = q11EdgeS005G000082F03AtanUp := by
  have hBridge1 : q11EdgeS005G000082F03AtanRatio = N3.frac (-124863620480229124487) (3281639925383416497948) := by simp only [q11EdgeS005G000082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3281639925383416497948 : Nat) := by decide +kernel
  have hInt3 : ((-41835486441 : Int)-1) * 3281639925383416497948 < (-124863620480229124487 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-124863620480229124487 : Int) * 1099511627776 ≤ (-41835486441 : Int) * 3281639925383416497948 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082F03AtanRatio) = N3.frac (-41835486441) 1099511627776 := root129_rup_cert (-41835486441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F03AtanUp = N3.frac (-41835486441) (1099511627776) := by simp only [q11EdgeS005G000082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-41835486441 : Int) * 1099511627776 = (-41835486441 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082F03AtanRatio) = q11EdgeS005G000082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082F03AtanH0 : Rat := ((8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G000082F03AtanH1 : Rat := ((9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G000082F03AtanH2 : Rat := ((19111879120696196839668300552037357101960140615352552437127511087928267917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G000082F03AtanH3 : Rat := ((9032870810604014373897160578550389343555204620559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G000082F03AtanH4 : Rat := ((3320608036107093007348415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G000082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F03AtanP1 : Rat := ((437551981459691454841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G000082F03AtanP2 : Rat := ((191451736479302174640219413695835142335281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G000082F03AtanP3 : Rat := ((83770086650417359285442134682088716011509664984260633092545321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G000082F03AtanP4 : Rat := ((36653767400940163036620938960783017992512497602470142627304647328866768602217348961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G000082F03AtanP5 : Rat := ((16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G000082F03AtanP6 : Rat := ((7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G000082F03AtanH6_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 6 0 = q11EdgeS005G000082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082F03AtanH5_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 5 1 = q11EdgeS005G000082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-437551981459691454841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH6)) = q11EdgeS005G000082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F03AtanDown ^ 2) 5 0 q11EdgeS005G000082F03AtanH6 q11EdgeS005G000082F03AtanH5 q11EdgeS005G000082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8ceea2a3876de22 : q11EdgeS005G000082F03AtanH4 = N3.frac (3320608036107093007348415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanH4_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 4 2 = q11EdgeS005G000082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH4 = N3.frac (3320608036107093007348415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8ceea2a3876de22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-437551981459691454841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-437551981459691454841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH5) = N3.frac (-437551981459691454841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-437551981459691454841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320608036107093007348415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH5)) = N3.frac (3320608036107093007348415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320608036107093007348415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320608036107093007348415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH5)) = q11EdgeS005G000082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F03AtanDown ^ 2) 4 1 q11EdgeS005G000082F03AtanH5 q11EdgeS005G000082F03AtanH4 q11EdgeS005G000082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5547583451d4e72 : q11EdgeS005G000082F03AtanH3 = N3.frac (9032870810604014373897160578550389343555204620559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanH3_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 3 3 = q11EdgeS005G000082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH3 = N3.frac (9032870810604014373897160578550389343555204620559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5547583451d4e72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F03AtanH4 = N3.frac (3320608036107093007348415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8ceea2a3876de22
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-437551981459691454841 : Int) * (3320608036107093007348415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1452938625849633212591331983087405795125427015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH4) = N3.frac (-1452938625849633212591331983087405795125427015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1452938625849633212591331983087405795125427015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032870810604014373897160578550389343555204620559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH4)) = N3.frac (9032870810604014373897160578550389343555204620559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032870810604014373897160578550389343555204620559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032870810604014373897160578550389343555204620559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH4)) = q11EdgeS005G000082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F03AtanDown ^ 2) 3 2 q11EdgeS005G000082F03AtanH4 q11EdgeS005G000082F03AtanH3 q11EdgeS005G000082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b8a4ec2a5651cf4f : q11EdgeS005G000082F03AtanH2 = N3.frac (19111879120696196839668300552037357101960140615352552437127511087928267917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanH2_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 2 4 = q11EdgeS005G000082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH2 = N3.frac (19111879120696196839668300552037357101960140615352552437127511087928267917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8a4ec2a5651cf4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F03AtanH3 = N3.frac (9032870810604014373897160578550389343555204620559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5547583451d4e72
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-437551981459691454841 : Int) * (9032870810604014373897160578550389343555204620559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3952350521449195820168539638911490446866691100751818756601212088676119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH3) = N3.frac (-3952350521449195820168539638911490446866691100751818756601212088676119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3952350521449195820168539638911490446866691100751818756601212088676119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19111879120696196839668300552037357101960140615352552437127511087928267917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH3)) = N3.frac (19111879120696196839668300552037357101960140615352552437127511087928267917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19111879120696196839668300552037357101960140615352552437127511087928267917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19111879120696196839668300552037357101960140615352552437127511087928267917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH3)) = q11EdgeS005G000082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F03AtanDown ^ 2) 2 3 q11EdgeS005G000082F03AtanH3 q11EdgeS005G000082F03AtanH2 q11EdgeS005G000082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31e452f3bc2aa2af : q11EdgeS005G000082F03AtanH1 = N3.frac (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanH1_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 1 5 = q11EdgeS005G000082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH1 = N3.frac (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31e452f3bc2aa2af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F03AtanH2 = N3.frac (19111879120696196839668300552037357101960140615352552437127511087928267917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8a4ec2a5651cf4f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-437551981459691454841 : Int) * (19111879120696196839668300552037357101960140615352552437127511087928267917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8362440578678726544100970847450166686603174622066768944535868236068364568017197728414954636197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH2) = N3.frac (-8362440578678726544100970847450166686603174622066768944535868236068364568017197728414954636197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8362440578678726544100970847450166686603174622066768944535868236068364568017197728414954636197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH2)) = N3.frac (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH2)) = q11EdgeS005G000082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F03AtanDown ^ 2) 1 4 q11EdgeS005G000082F03AtanH2 q11EdgeS005G000082F03AtanH1 q11EdgeS005G000082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1953bcb161014cdc : q11EdgeS005G000082F03AtanH0 = N3.frac (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanH0_exact : hsum (-q11EdgeS005G000082F03AtanDown ^ 2) 0 6 = q11EdgeS005G000082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge8 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (-437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F03AtanH0 = N3.frac (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1953bcb161014cdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F03AtanH1 = N3.frac (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31e452f3bc2aa2af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-437551981459691454841 : Int) * (9628610319142614809261563367534708787868567619604237720464968260805587038856357158820496023534683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4213017523844083217016068112052162701714141999848858151135027413986960003504132873838371677659922281484936803491750403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH1) = N3.frac (-4213017523844083217016068112052162701714141999848858151135027413986960003504132873838371677659922281484936803491750403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4213017523844083217016068112052162701714141999848858151135027413986960003504132873838371677659922281484936803491750403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH1)) = N3.frac (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F03AtanDown ^ 2)) * q11EdgeS005G000082F03AtanH1)) = q11EdgeS005G000082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F03AtanDown ^ 2) 0 5 q11EdgeS005G000082F03AtanH1 q11EdgeS005G000082F03AtanH0 q11EdgeS005G000082F03AtanH1_exact hBridge33
theorem q11EdgeS005G000082F03AtanP0_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_18a1e38615cbeb38 : q11EdgeS005G000082F03AtanP1 = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanP1_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP1 = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18a1e38615cbeb38
  have hBridge2 : q11EdgeS005G000082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge10 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (437551981459691454841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F03AtanP0 * (q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (437551981459691454841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (437551981459691454841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F03AtanP0 * (q11EdgeS005G000082F03AtanDown ^ 2)) = q11EdgeS005G000082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03AtanDown ^ 2) 0 q11EdgeS005G000082F03AtanP0 q11EdgeS005G000082F03AtanP1 q11EdgeS005G000082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d05fe98b6af65bc : q11EdgeS005G000082F03AtanP2 = N3.frac (191451736479302174640219413695835142335281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanP2_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP2 = N3.frac (191451736479302174640219413695835142335281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d05fe98b6af65bc
  have hBridge2 : q11EdgeS005G000082F03AtanP1 = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18a1e38615cbeb38
  have hBridge3 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge10 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (437551981459691454841 : Int) * (437551981459691454841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (191451736479302174640219413695835142335281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F03AtanP1 * (q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (191451736479302174640219413695835142335281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191451736479302174640219413695835142335281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (191451736479302174640219413695835142335281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F03AtanP1 * (q11EdgeS005G000082F03AtanDown ^ 2)) = q11EdgeS005G000082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03AtanDown ^ 2) 1 q11EdgeS005G000082F03AtanP1 q11EdgeS005G000082F03AtanP2 q11EdgeS005G000082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a31c585f54ec2701 : q11EdgeS005G000082F03AtanP3 = N3.frac (83770086650417359285442134682088716011509664984260633092545321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanP3_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP3 = N3.frac (83770086650417359285442134682088716011509664984260633092545321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a31c585f54ec2701
  have hBridge2 : q11EdgeS005G000082F03AtanP2 = N3.frac (191451736479302174640219413695835142335281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d05fe98b6af65bc
  have hBridge3 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge10 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (191451736479302174640219413695835142335281 : Int) * (437551981459691454841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (83770086650417359285442134682088716011509664984260633092545321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F03AtanP2 * (q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (83770086650417359285442134682088716011509664984260633092545321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83770086650417359285442134682088716011509664984260633092545321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (83770086650417359285442134682088716011509664984260633092545321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F03AtanP2 * (q11EdgeS005G000082F03AtanDown ^ 2)) = q11EdgeS005G000082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03AtanDown ^ 2) 2 q11EdgeS005G000082F03AtanP2 q11EdgeS005G000082F03AtanP3 q11EdgeS005G000082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92030673a4855a08 : q11EdgeS005G000082F03AtanP4 = N3.frac (36653767400940163036620938960783017992512497602470142627304647328866768602217348961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanP4_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP4 = N3.frac (36653767400940163036620938960783017992512497602470142627304647328866768602217348961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92030673a4855a08
  have hBridge2 : q11EdgeS005G000082F03AtanP3 = N3.frac (83770086650417359285442134682088716011509664984260633092545321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a31c585f54ec2701
  have hBridge3 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge10 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83770086650417359285442134682088716011509664984260633092545321 : Int) * (437551981459691454841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (36653767400940163036620938960783017992512497602470142627304647328866768602217348961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F03AtanP3 * (q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (36653767400940163036620938960783017992512497602470142627304647328866768602217348961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36653767400940163036620938960783017992512497602470142627304647328866768602217348961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (36653767400940163036620938960783017992512497602470142627304647328866768602217348961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F03AtanP3 * (q11EdgeS005G000082F03AtanDown ^ 2)) = q11EdgeS005G000082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03AtanDown ^ 2) 3 q11EdgeS005G000082F03AtanP3 q11EdgeS005G000082F03AtanP4 q11EdgeS005G000082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b0a10ae26d0683f5 : q11EdgeS005G000082F03AtanP5 = N3.frac (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanP5_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP5 = N3.frac (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b0a10ae26d0683f5
  have hBridge2 : q11EdgeS005G000082F03AtanP4 = N3.frac (36653767400940163036620938960783017992512497602470142627304647328866768602217348961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92030673a4855a08
  have hBridge3 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge10 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36653767400940163036620938960783017992512497602470142627304647328866768602217348961 : Int) * (437551981459691454841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F03AtanP4 * (q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F03AtanP4 * (q11EdgeS005G000082F03AtanDown ^ 2)) = q11EdgeS005G000082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03AtanDown ^ 2) 4 q11EdgeS005G000082F03AtanP4 q11EdgeS005G000082F03AtanP5 q11EdgeS005G000082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fcd3ce4cf623e688 : q11EdgeS005G000082F03AtanP6 = N3.frac (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanP6_exact : (q11EdgeS005G000082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G000082F03AtanP6 = N3.frac (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fcd3ce4cf623e688
  have hBridge2 : q11EdgeS005G000082F03AtanP5 = N3.frac (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b0a10ae26d0683f5
  have hBridge3 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20917743221 : Int) * (-20917743221 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (437551981459691454841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F03AtanDown ^ 2) = (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanDown) := pow_two q11EdgeS005G000082F03AtanDown
  have hBridge10 : (q11EdgeS005G000082F03AtanDown ^ 2) = N3.frac (437551981459691454841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16037928554244013261078270285862702625308290678723310667683717468862456468095991465065634903372269770201 : Int) * (437551981459691454841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F03AtanP5 * (q11EdgeS005G000082F03AtanDown ^ 2)) = N3.frac (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F03AtanP5 * (q11EdgeS005G000082F03AtanDown ^ 2)) = q11EdgeS005G000082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F03AtanDown ^ 2) 5 q11EdgeS005G000082F03AtanP5 q11EdgeS005G000082F03AtanP6 q11EdgeS005G000082F03AtanP5_exact hBridge19
def q11EdgeS005G000082F03AtanSeries : QI := ⟨((-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749 : Rat) / (45045 * 2 ^ 507)), ((-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G000082F03AtanShifted : QI := ⟨((372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G000082F03AtanPositive : QI := ⟨((2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G000082F03AtanValue : QI := ⟨((1499567252531 : Rat) / 1099511627776), ((1499567252533 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_23b16e3e0c25d773 : q11EdgeS005G000082F03AtanSeries.lo = N3.frac (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ceff965817e57341 : q11EdgeS005G000082F03AtanSeries.hi = N3.frac (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanSeries_exact : atser q11EdgeS005G000082F03AtanRatio = q11EdgeS005G000082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082F03AtanRatio q11EdgeS005G000082F03AtanDown q11EdgeS005G000082F03AtanUp q11EdgeS005G000082F03AtanH0 q11EdgeS005G000082F03AtanP6 q11EdgeS005G000082F03AtanSeries
    q11EdgeS005G000082F03AtanDown_exact q11EdgeS005G000082F03AtanUp_exact q11EdgeS005G000082F03AtanH0_exact q11EdgeS005G000082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F03AtanDown = N3.frac (-20917743221) (549755813888) := by simp only [q11EdgeS005G000082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F03AtanUp = N3.frac (-41835486441) (1099511627776) := by simp only [q11EdgeS005G000082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F03AtanH0 = N3.frac (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1953bcb161014cdc
  have hBridge7 : q11EdgeS005G000082F03AtanP6 = N3.frac (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fcd3ce4cf623e688
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-20917743221 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20917743221 : Int) * (8733575876588595626897983864495795634712768838618568594933078517911544300043717292313389313005618970223792886326947765757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-182686697587600228780455547240124311721014412656153606231384898116704932859880657394928874709657133349307744500873535216784582683297 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanH0) = N3.frac (-182686697587600228780455547240124311721014412656153606231384898116704932859880657394928874709657133349307744500873535216784582683297) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G000082F03AtanDown) = N3.frac (20917743221) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20917743221) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20917743221 : Int) * (7017427417418432669511513600532228655797590046807337381764681265272616811050253094842637664809620954702409465861022438993041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) = N3.frac (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) / (13 : Rat)) = N3.frac (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-182686697587600228780455547240124311721014412656153606231384898116704932859880657394928874709657133349307744500873535216784582683297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanH0) - (((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) / (13 : Rat))) = N3.frac (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-182686697587600228780455547240124311721014412656153606231384898116704932859880657394928874709657133349307744500873535216784582683297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (146788744789563957293119396998982327956831981549741254210468050553881983016277069564978854074830718980805873676880633051375569443925061 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-717777663244783390712331997128114124294385222644050547741837991557761192891081375244955435636805954469955401310079786149962730532840785285430628421622976019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanH0) + (((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) / (13 : Rat))) = N3.frac (-717777663244783390712331997128114124294385222644050547741837991557761192891081375244955435636805954469955401310079786149962730532840785285430628421622976019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-41835486441 : Int) * 549755813888 - (-20917743221 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G000082F03AtanUp - q11EdgeS005G000082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-717777663244783390712331997128114124294385222644050547741837991557761192891081375244955435636805954469955401310079786149962730532840785285430628421622976019 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanH0) + (((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F03AtanUp - q11EdgeS005G000082F03AtanDown)) = N3.frac (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G000082F03AtanSeries.lo = N3.frac (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23b16e3e0c25d773
  have hBridge53 : q11EdgeS005G000082F03AtanSeries.hi = N3.frac (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ceff965817e57341
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanH0) - (((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) / (13 : Rat))) = q11EdgeS005G000082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G000082F03AtanDown * q11EdgeS005G000082F03AtanH0) + (((-q11EdgeS005G000082F03AtanDown) * q11EdgeS005G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F03AtanUp - q11EdgeS005G000082F03AtanDown)) = q11EdgeS005G000082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8e95483dd55e8206 : q11EdgeS005G000082F03AtanShifted.lo = N3.frac (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56c5c0077edcb3ea : q11EdgeS005G000082F03AtanShifted.hi = N3.frac (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanShifted_exact : atanS q11EdgeS005G000082F03AtanReduced = q11EdgeS005G000082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082F03AtanReduced q11EdgeS005G000082F03AtanRatio q11EdgeS005G000082F03AtanIndex q11EdgeS005G000082F03AtanSeries q11EdgeS005G000082F03AtanShifted
    q11EdgeS005G000082F03AtanIndex_exact q11EdgeS005G000082F03AtanRatio_exact q11EdgeS005G000082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F03AtanSeries.lo = N3.frac (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23b16e3e0c25d773
  have hBridge9 : q11EdgeS005G000082F03AtanSeries.hi = N3.frac (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ceff965817e57341
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-717777663244783391729577998519792348335702643846998080482683623697468084569624965583357577939606046555258860048656668686947435113623572331463324668023648749 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G000082F03AtanSeries.lo) = N3.frac (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-717777663227617965486625958302115095093209297809767637178319482586758907094410858890568675095018944165695758263095605960465201073816682006075948146766794259 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G000082F03AtanSeries.hi) = N3.frac (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082F03AtanShifted.lo = N3.frac (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e95483dd55e8206
  have hBridge21 : q11EdgeS005G000082F03AtanShifted.hi = N3.frac (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c5c0077edcb3ea
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G000082F03AtanSeries.lo) = q11EdgeS005G000082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G000082F03AtanSeries.hi) = q11EdgeS005G000082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa61e550ceb0fea1 : q11EdgeS005G000082F03AtanPositive.lo = N3.frac (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93c1819ff6d83a12 : q11EdgeS005G000082F03AtanPositive.hi = N3.frac (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F03AtanPositive_exact : atanP q11EdgeS005G000082F03AtanMagnitude = q11EdgeS005G000082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082F03AtanMagnitude q11EdgeS005G000082F03AtanReduced q11EdgeS005G000082F03AtanShifted q11EdgeS005G000082F03AtanPositive
    q11EdgeS005G000082F03AtanReduced_exact q11EdgeS005G000082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F03AtanMagnitude = N3.frac (779495489530229124487) (163657967262500000000) := by simp only [q11EdgeS005G000082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 163657967262500000000 < (779495489530229124487 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082F03AtanShifted.lo = N3.frac (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e95483dd55e8206
  have hBridge24 : q11EdgeS005G000082F03AtanShifted.hi = N3.frac (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c5c0077edcb3ea
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (372490679567373466756688085397299930489224767150386398758860350055652819258633432432610026858719726138983494791791248523398358549834892020987338454306959699728632564755549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F03AtanShifted.hi) = N3.frac (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (372490679565736444139281315694346232222300114737018951909024630642134323703095591515993889197691480679170316870437043102641939667888563682799969536893165867168825838064547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F03AtanShifted.lo) = N3.frac (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082F03AtanPositive.lo = N3.frac (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa61e550ceb0fea1
  have hBridge46 : q11EdgeS005G000082F03AtanPositive.hi = N3.frac (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93c1819ff6d83a12
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F03AtanShifted.hi) = q11EdgeS005G000082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F03AtanShifted.lo) = q11EdgeS005G000082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082F03AtanValue_exact : atanI q11EdgeS005G000082F03AtanArgument = q11EdgeS005G000082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082F03AtanArgument q11EdgeS005G000082F03AtanMagnitude q11EdgeS005G000082F03AtanPositive q11EdgeS005G000082F03AtanValue
    q11EdgeS005G000082F03AtanMagnitude_exact q11EdgeS005G000082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F03AtanArgument = N3.frac (779495489530229124487) (163657967262500000000) := by simp only [q11EdgeS005G000082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 163657967262500000000 ≤ (779495489530229124487 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F03AtanPositive.lo = N3.frac (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa61e550ceb0fea1
  have hBridge10 : q11EdgeS005G000082F03AtanPositive.hi = N3.frac (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93c1819ff6d83a12
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1499567252531 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1125003624784927900460334722778119393675350002639066891009354292123735673064929506471189079915949954750718038232218941580146410371702436149314002892534951962030907857043456 rfl
  have hInt13 : (2454825357842355162390402811558925467085168886894038229889550578493250641945553781020588941366364179071792484944274803040350324977964436031637633711051309849036616425984931 : Int) * 1099511627776 < ((1499567252531 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 674921667362065636340741081587105262227953720066131515268414991029222662616815675715296531763985992012730334406037203422419401653558886239445561624841048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G000082F03AtanPositive.lo) = N3.frac (1499567252531) 1099511627776 := root129_rdn_cert (1499567252531 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1499567252533 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1125003745304173730894505762601880542164578026506758594315876266040365623384739095988684291440025225585983231759409893759026216542421251811133366425858342237953751030693887 rfl
  have hInt17 : (2454825357843992185016809207722614133036098918329231800018902816520295129532480468352969870705801150442538090924028688194923985723102045094837831688591410293540220975262813 : Int) * 1099511627776 ≤ (1499567252533 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 674921546842819805906570041763344113738725696198439811961893017112592712297006086197801320239910721177465140878846251243539595482840070577626198091517657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G000082F03AtanPositive.hi) = N3.frac (1499567252533) 1099511627776 := root129_rup_cert (1499567252533 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082F03AtanValue.lo = N3.frac (1499567252531) (1099511627776) := by simp only [q11EdgeS005G000082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082F03AtanValue.hi = N3.frac (1499567252533) (1099511627776) := by simp only [q11EdgeS005G000082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1499567252531 : Int) * 1099511627776 = (1499567252531 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082F03AtanPositive.lo) = q11EdgeS005G000082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1499567252533 : Int) * 1099511627776 = (1499567252533 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082F03AtanPositive.hi) = q11EdgeS005G000082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082F03 : EV := ⟨⟨((5229882941965 : Rat) / 1099511627776), ((5229882941973 : Rat) / 1099511627776)⟩, ⟨((1812526648313 : Rat) / 1099511627776), ((906263324157 : Rat) / 549755813888)⟩, ⟨((1499567252531 : Rat) / 1099511627776), ((1499567252533 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G000082F03AtU_exact : edge q11EdgeS005G000082F03U q11EdgeS005G000082Y = q11EdgeS005G000082F03 := by
  refine q11Edge082_exact q11EdgeS005G000082F03U q11EdgeS005G000082Y q11EdgeS005G000082F03LogArgument q11EdgeS005G000082F03AtanArgument q11EdgeS005G000082F03LogValue q11EdgeS005G000082F03AtanValue q11EdgeS005G000082F03
    q11EdgeS005G000082F03LogArgument_exact q11EdgeS005G000082F03AtanArgument_exact q11EdgeS005G000082F03LogValue_exact q11EdgeS005G000082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F03U = N3.frac (2338486468590687373461) (459594294761086445000) := by simp only [q11EdgeS005G000082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (2338486468590687373461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082F03LogValue.lo = N3.frac (1812526648313) (549755813888) := by simp only [q11EdgeS005G000082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082F03LogValue.hi = N3.frac (906263324157) (274877906944) := by simp only [q11EdgeS005G000082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1812526648313 : Int) * (1099511627776 : Int) = (1812526648313 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) = N3.frac (1812526648313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (906263324157 : Int) * (549755813888 : Int) = (906263324157 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) = N3.frac (906263324157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082F03AtanValue.lo = N3.frac (1499567252531) (1099511627776) := by simp only [q11EdgeS005G000082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082F03AtanValue.hi = N3.frac (1499567252533) (1099511627776) := by simp only [q11EdgeS005G000082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1812526648313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (713015020537 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) - (1 : Rat)) = N3.frac (713015020537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2338486468590687373461 : Int) * (713015020537 : Int) * (505329271149324906164199096320000 : Int) = (1667375977427685563035241503768557 : Int) * 459594294761086445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) - (1 : Rat))) = N3.frac (1667375977427685563035241503768557) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (1499567252531 : Int) * (3158307944683280663526244352 : Int) = (4601552406049415029994765625 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.lo) = N3.frac (4601552406049415029994765625) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1667375977427685563035241503768557 : Int) * 3158307944683280663526244352 + (4601552406049415029994765625 : Int) * 505329271149324906164199096320000) * (505329271149324906164199096320000 : Int) = (2403624362395591967834404003768557 : Int) * 505329271149324906164199096320000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.lo)) = N3.frac (2403624362395591967834404003768557) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((906263324157 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (356507510269 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) - (1 : Rat)) = N3.frac (356507510269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2338486468590687373461 : Int) * (356507510269 : Int) * (252664635574662453082099548160000 : Int) = (833687988715012024751916095571009 : Int) * 459594294761086445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) - (1 : Rat))) = N3.frac (833687988715012024751916095571009) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (1499567252533 : Int) * (3158307944683280663526244352 : Int) = (4601552406055552203767109375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.hi) = N3.frac (4601552406055552203767109375) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((833687988715012024751916095571009 : Int) * 3158307944683280663526244352 + (4601552406055552203767109375 : Int) * 252664635574662453082099548160000) * (252664635574662453082099548160000 : Int) = (1201812181199456201053284845571009 : Int) * 252664635574662453082099548160000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.hi)) = N3.frac (1201812181199456201053284845571009) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (505329271149324906164199096320000 : Nat) := by decide +kernel
  have hInt79 : (5229882941965 : Int) * 505329271149324906164199096320000 ≤ (2403624362395591967834404003768557 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2403624362395591967834404003768557 : Int) * 1099511627776 < ((5229882941965 : Int)+1) * 505329271149324906164199096320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.lo))) = N3.frac (5229882941965) 1099511627776 := root129_rdn_cert (5229882941965 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (252664635574662453082099548160000 : Nat) := by decide +kernel
  have hInt83 : ((5229882941973 : Int)-1) * 252664635574662453082099548160000 < (1201812181199456201053284845571009 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1201812181199456201053284845571009 : Int) * 1099511627776 ≤ (5229882941973 : Int) * 252664635574662453082099548160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.hi))) = N3.frac (5229882941973) 1099511627776 := root129_rup_cert (5229882941973 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082F03.g.lo = N3.frac (5229882941965) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5229882941965 : Int) * 1099511627776 = (5229882941965 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.lo))) = q11EdgeS005G000082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082F03.g.hi = N3.frac (5229882941973) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5229882941973 : Int) * 1099511627776 = (5229882941973 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F03AtanValue.hi))) = q11EdgeS005G000082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082F03.l.lo = N3.frac (1812526648313) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1812526648313 : Int) * 1099511627776 = (1812526648313 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.lo) = q11EdgeS005G000082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082F03.l.hi = N3.frac (906263324157) (549755813888) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (906263324157 : Int) * 549755813888 = (906263324157 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F03LogValue.hi) = q11EdgeS005G000082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082F03.a.lo = N3.frac (1499567252531) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1499567252531 : Int) * 1099511627776 = (1499567252531 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082F03AtanValue.lo = q11EdgeS005G000082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082F03.a.hi = N3.frac (1499567252533) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1499567252533 : Int) * 1099511627776 = (1499567252533 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082F03AtanValue.hi = q11EdgeS005G000082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082F03_exact : edge (q11EdgeS005G000082X + frequencyEdge 3) q11EdgeS005G000082Y = q11EdgeS005G000082F03 := by
  rw [q11EdgeS005G000082F03U_exact]
  exact q11EdgeS005G000082F03AtU_exact

end Li2Lean.P0.Q11Data
end
