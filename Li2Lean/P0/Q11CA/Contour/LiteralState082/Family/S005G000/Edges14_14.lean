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

def q11EdgeS005G000082E0U : Rat := ((729906436926884815961 : Rat) / 459594294761086445000)
def q11EdgeS005G000082E0LogArgument : Rat := ((773818778903742177755490562051056840353521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082E0AtanArgument : Rat := ((729906436926884815961 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082E0U_exact : q11EdgeS005G000082X = q11EdgeS005G000082E0U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0U = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729906436926884815961 : Int) * 459594294761086445000 = (729906436926884815961 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082X = q11EdgeS005G000082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G000082E0LogArgument_exact : q11EdgeS005G000082E0U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082E0LogArgument := by
  have hBridge1 : q11EdgeS005G000082E0U = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729906436926884815961 : Int) * (729906436926884815961 : Int) * (211226915776940411304742236762738025000000 : Int) = (532763406667300482060334312051056840353521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0U * q11EdgeS005G000082E0U) = N3.frac (532763406667300482060334312051056840353521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0U ^ 2) = (q11EdgeS005G000082E0U * q11EdgeS005G000082E0U) := pow_two q11EdgeS005G000082E0U
  have hBridge8 : (q11EdgeS005G000082E0U ^ 2) = N3.frac (532763406667300482060334312051056840353521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((532763406667300482060334312051056840353521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (773818778903742177755490562051056840353521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082E0U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (773818778903742177755490562051056840353521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082E0LogArgument = N3.frac (773818778903742177755490562051056840353521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (773818778903742177755490562051056840353521 : Int) * 211226915776940411304742236762738025000000 = (773818778903742177755490562051056840353521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082E0U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082E0AtanArgument_exact : q11EdgeS005G000082E0U / q11EdgeS005G000082Y = q11EdgeS005G000082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G000082E0U = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (729906436926884815961 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (729906436926884815961 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0U / q11EdgeS005G000082Y) = N3.frac (729906436926884815961) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082E0AtanArgument = N3.frac (729906436926884815961) (490973901787500000000) := by simp only [q11EdgeS005G000082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (729906436926884815961 : Int) * 490973901787500000000 = (729906436926884815961 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082E0U / q11EdgeS005G000082Y) = q11EdgeS005G000082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082E0LogK : Int := 2
def q11EdgeS005G000082E0LogDown : Rat := ((1007000862161 : Rat) / 1099511627776)
def q11EdgeS005G000082E0LogUp : Rat := ((503500431081 : Rat) / 549755813888)
def q11EdgeS005G000082E0LogY : Rat := ((-92510765615 : Rat) / 2106512489937)
theorem q11EdgeS005G000082E0LogK_exact : logRed q11EdgeS005G000082E0LogArgument = q11EdgeS005G000082E0LogK := by
  have hBridge1 : q11EdgeS005G000082E0LogArgument = N3.frac (773818778903742177755490562051056840353521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-100030482877739982965321172083608605211119 : Int) * 773818778903742177755490562051056840353521 + (366456451957789645076557067515531127836432 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082E0LogArgument.num = (773818778903742177755490562051056840353521 : Int) ∧ q11EdgeS005G000082E0LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (-100030482877739982965321172083608605211119) (366456451957789645076557067515531127836432) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 773818778903742177755490562051056840353521 := by decide +kernel
  have hInt6 : (773818778903742177755490562051056840353521 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 773818778903742177755490562051056840353521 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (844907663107761645218968947050952100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (773818778903742177755490562051056840353521 : Int) * 1 * (844907663107761645218968947050952100000000 : Int) = (773818778903742177755490562051056840353521 : Int) * 211226915776940411304742236762738025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082E0LogArgument / pow2z (2 : Int)) = N3.frac (773818778903742177755490562051056840353521) (844907663107761645218968947050952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (844907663107761645218968947050952100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (773818778903742177755490562051056840353521 : Int) * 3 ≤ (4 : Int) * 844907663107761645218968947050952100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (844907663107761645218968947050952100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 844907663107761645218968947050952100000000 ≤ (773818778903742177755490562051056840353521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 773818778903742177755490562051056840353521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G000082E0LogDown_exact : rdn (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK) = q11EdgeS005G000082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G000082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogArgument = N3.frac (773818778903742177755490562051056840353521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (844907663107761645218968947050952100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (773818778903742177755490562051056840353521 : Int) * 1 * (844907663107761645218968947050952100000000 : Int) = (773818778903742177755490562051056840353521 : Int) * 211226915776940411304742236762738025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK) = N3.frac (773818778903742177755490562051056840353521) (844907663107761645218968947050952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (844907663107761645218968947050952100000000 : Nat) := by decide +kernel
  have hInt17 : (1007000862161 : Int) * 844907663107761645218968947050952100000000 ≤ (773818778903742177755490562051056840353521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (773818778903742177755490562051056840353521 : Int) * 1099511627776 < ((1007000862161 : Int)+1) * 844907663107761645218968947050952100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK)) = N3.frac (1007000862161) 1099511627776 := root129_rdn_cert (1007000862161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082E0LogDown = N3.frac (1007000862161) (1099511627776) := by simp only [q11EdgeS005G000082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1007000862161 : Int) * 1099511627776 = (1007000862161 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK)) = q11EdgeS005G000082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082E0LogUp_exact : rup (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK) = q11EdgeS005G000082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G000082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogArgument = N3.frac (773818778903742177755490562051056840353521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (844907663107761645218968947050952100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (773818778903742177755490562051056840353521 : Int) * 1 * (844907663107761645218968947050952100000000 : Int) = (773818778903742177755490562051056840353521 : Int) * 211226915776940411304742236762738025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK) = N3.frac (773818778903742177755490562051056840353521) (844907663107761645218968947050952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (844907663107761645218968947050952100000000 : Nat) := by decide +kernel
  have hInt17 : ((1007000862162 : Int)-1) * 844907663107761645218968947050952100000000 < (773818778903742177755490562051056840353521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (773818778903742177755490562051056840353521 : Int) * 1099511627776 ≤ (1007000862162 : Int) * 844907663107761645218968947050952100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK)) = N3.frac (1007000862162) 1099511627776 := root129_rup_cert (1007000862162 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082E0LogUp = N3.frac (503500431081) (549755813888) := by simp only [q11EdgeS005G000082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1007000862162 : Int) * 549755813888 = (503500431081 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082E0LogArgument / pow2z q11EdgeS005G000082E0LogK)) = q11EdgeS005G000082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082E0LogY_exact : logCoordinate q11EdgeS005G000082E0LogDown = q11EdgeS005G000082E0LogY := by
  have hBridge1 : q11EdgeS005G000082E0LogDown = N3.frac (1007000862161) (1099511627776) := by simp only [q11EdgeS005G000082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1007000862161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-92510765615 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082E0LogDown - (1 : Rat)) = N3.frac (-92510765615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1007000862161 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2106512489937 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082E0LogDown + (1 : Rat)) = N3.frac (2106512489937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-92510765615 : Int) * 1099511627776 * (2106512489937 : Int) = (-92510765615 : Int) * 1099511627776 * (2106512489937 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082E0LogDown - (1 : Rat)) / (q11EdgeS005G000082E0LogDown + (1 : Rat))) = N3.frac (-92510765615) (2106512489937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082E0LogDown = ((q11EdgeS005G000082E0LogDown - (1 : Rat)) / (q11EdgeS005G000082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082E0LogDown = N3.frac (-92510765615) (2106512489937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-92510765615 : Int) * 2106512489937 = (-92510765615 : Int) * 2106512489937 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082E0LogDown = q11EdgeS005G000082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082E0LogH0 : Rat := ((44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716 : Rat) / 44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791)
def q11EdgeS005G000082E0LogH1 : Rat := ((3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133 : Rat) / 9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039)
def q11EdgeS005G000082E0LogH2 : Rat := ((2245703824996825191336856785778235941503554939191583967433449784616535066656 : Rat) / 11213048631949705805679584822417211030974810521360361792565775814336355550155)
def q11EdgeS005G000082E0LogH3 : Rat := ((72306875537709868041916582858335580300227254517757 : Rat) / 505388813021782572092708813761241039086588069245999)
def q11EdgeS005G000082E0LogH4 : Rat := ((1810680286987349480957692 : Rat) / 16270447857622124929634553)
def q11EdgeS005G000082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082E0LogP1 : Rat := ((8558241754673466328225 : Rat) / 4437394870260579526263969)
def q11EdgeS005G000082E0LogP2 : Rat := ((73243501931436371816710084308552863431650625 : Rat) / 19690473234614905406209434302386014509867067632961)
def q11EdgeS005G000082E0LogP3 : Rat := ((626835596488125434788142227469932948315623388913819869669776390625 : Rat) / 87374404924283421862438323291562683358245276789821000981032019332491082209)
def q11EdgeS005G000082E0LogP4 : Rat := ((5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625 : Rat) / 387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521)
def q11EdgeS005G000082E0LogP5 : Rat := ((45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625 : Rat) / 1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849)
def q11EdgeS005G000082E0LogP6 : Rat := ((392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625 : Rat) / 7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681)
theorem q11EdgeS005G000082E0LogH6_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 6 0 = q11EdgeS005G000082E0LogH6 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082E0LogH5_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 5 1 = q11EdgeS005G000082E0LogH5 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8558241754673466328225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4437394870260579526263969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH6)) = q11EdgeS005G000082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 5 0 q11EdgeS005G000082E0LogH6 q11EdgeS005G000082E0LogH5 q11EdgeS005G000082E0LogH6_exact hBridge32
theorem q11EdgeS005G000082E0LogH4_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 4 2 = q11EdgeS005G000082E0LogH4 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH4 = N3.frac (1810680286987349480957692) (16270447857622124929634553) := by simp only [q11EdgeS005G000082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48811343572866374788903659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8558241754673466328225 : Int) * (1 : Int) * (48811343572866374788903659 : Int) = (8558241754673466328225 : Int) * 4437394870260579526263969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH5) = N3.frac (8558241754673466328225) (48811343572866374788903659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48811343572866374788903659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16270447857622124929634553 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48811343572866374788903659 + (8558241754673466328225 : Int) * 9) * (16270447857622124929634553 : Int) = (1810680286987349480957692 : Int) * 9 * 48811343572866374788903659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH5)) = N3.frac (1810680286987349480957692) (16270447857622124929634553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16270447857622124929634553 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16270447857622124929634553 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1810680286987349480957692 : Int) * 16270447857622124929634553 = (1810680286987349480957692 : Int) * 16270447857622124929634553 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH5)) = q11EdgeS005G000082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 4 1 q11EdgeS005G000082E0LogH5 q11EdgeS005G000082E0LogH4 q11EdgeS005G000082E0LogH5_exact hBridge32
theorem q11EdgeS005G000082E0LogH3_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 3 3 = q11EdgeS005G000082E0LogH3 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH3 = N3.frac (72306875537709868041916582858335580300227254517757) (505388813021782572092708813761241039086588069245999) := by simp only [q11EdgeS005G000082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E0LogH4 = N3.frac (1810680286987349480957692) (16270447857622124929634553) := by simp only [q11EdgeS005G000082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16270447857622124929634553 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72198401860254653156101259108748719869512581320857 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8558241754673466328225 : Int) * (1810680286987349480957692 : Int) * (72198401860254653156101259108748719869512581320857 : Int) = (15496239636459269402189107083837204387810456700 : Int) * 4437394870260579526263969 * 16270447857622124929634553 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH4) = N3.frac (15496239636459269402189107083837204387810456700) (72198401860254653156101259108748719869512581320857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72198401860254653156101259108748719869512581320857 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (505388813021782572092708813761241039086588069245999 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72198401860254653156101259108748719869512581320857 + (15496239636459269402189107083837204387810456700 : Int) * 7) * (505388813021782572092708813761241039086588069245999 : Int) = (72306875537709868041916582858335580300227254517757 : Int) * 7 * 72198401860254653156101259108748719869512581320857 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH4)) = N3.frac (72306875537709868041916582858335580300227254517757) (505388813021782572092708813761241039086588069245999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505388813021782572092708813761241039086588069245999 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (505388813021782572092708813761241039086588069245999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72306875537709868041916582858335580300227254517757 : Int) * 505388813021782572092708813761241039086588069245999 = (72306875537709868041916582858335580300227254517757 : Int) * 505388813021782572092708813761241039086588069245999 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH4)) = q11EdgeS005G000082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 3 2 q11EdgeS005G000082E0LogH4 q11EdgeS005G000082E0LogH3 q11EdgeS005G000082E0LogH4_exact hBridge32
theorem q11EdgeS005G000082E0LogH2_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 2 4 = q11EdgeS005G000082E0LogH2 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH2 = N3.frac (2245703824996825191336856785778235941503554939191583967433449784616535066656) (11213048631949705805679584822417211030974810521360361792565775814336355550155) := by simp only [q11EdgeS005G000082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E0LogH3 = N3.frac (72306875537709868041916582858335580300227254517757) (505388813021782572092708813761241039086588069245999) := by simp only [q11EdgeS005G000082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (505388813021782572092708813761241039086588069245999 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2242609726389941161135916964483442206194962104272072358513155162867271110031 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8558241754673466328225 : Int) * (72306875537709868041916582858335580300227254517757 : Int) * (2242609726389941161135916964483442206194962104272072358513155162867271110031 : Int) = (618819721376806040187964258958747061718566983902321784058924349852791325 : Int) * 4437394870260579526263969 * 505388813021782572092708813761241039086588069245999 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH3) = N3.frac (618819721376806040187964258958747061718566983902321784058924349852791325) (2242609726389941161135916964483442206194962104272072358513155162867271110031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2242609726389941161135916964483442206194962104272072358513155162867271110031 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11213048631949705805679584822417211030974810521360361792565775814336355550155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2242609726389941161135916964483442206194962104272072358513155162867271110031 + (618819721376806040187964258958747061718566983902321784058924349852791325 : Int) * 5) * (11213048631949705805679584822417211030974810521360361792565775814336355550155 : Int) = (2245703824996825191336856785778235941503554939191583967433449784616535066656 : Int) * 5 * 2242609726389941161135916964483442206194962104272072358513155162867271110031 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH3)) = N3.frac (2245703824996825191336856785778235941503554939191583967433449784616535066656) (11213048631949705805679584822417211030974810521360361792565775814336355550155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11213048631949705805679584822417211030974810521360361792565775814336355550155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11213048631949705805679584822417211030974810521360361792565775814336355550155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2245703824996825191336856785778235941503554939191583967433449784616535066656 : Int) * 11213048631949705805679584822417211030974810521360361792565775814336355550155 = (2245703824996825191336856785778235941503554939191583967433449784616535066656 : Int) * 11213048631949705805679584822417211030974810521360361792565775814336355550155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH3)) = q11EdgeS005G000082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 2 3 q11EdgeS005G000082E0LogH3 q11EdgeS005G000082E0LogH2 q11EdgeS005G000082E0LogH3_exact hBridge32
theorem q11EdgeS005G000082E0LogH1_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 1 5 = q11EdgeS005G000082E0LogH1 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH1 = N3.frac (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133) (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039) := by simp only [q11EdgeS005G000082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E0LogH2 = N3.frac (2245703824996825191336856785778235941503554939191583967433449784616535066656) (11213048631949705805679584822417211030974810521360361792565775814336355550155) := by simp only [q11EdgeS005G000082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11213048631949705805679584822417211030974810521360361792565775814336355550155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8558241754673466328225 : Int) * (2245703824996825191336856785778235941503554939191583967433449784616535066656 : Int) * (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) = (3843855248743548835847915331411469647533993875732893989233569073467344137950233463117354389833120 : Int) * 4437394870260579526263969 * 11213048631949705805679584822417211030974810521360361792565775814336355550155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH2) = N3.frac (3843855248743548835847915331411469647533993875732893989233569073467344137950233463117354389833120) (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 + (3843855248743548835847915331411469647533993875732893989233569073467344137950233463117354389833120 : Int) * 3) * (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) = (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133 : Int) * 3 * 9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH2)) = N3.frac (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133) (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133 : Int) * 9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 = (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133 : Int) * 9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH2)) = q11EdgeS005G000082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 1 4 q11EdgeS005G000082E0LogH2 q11EdgeS005G000082E0LogH1 q11EdgeS005G000082E0LogH2_exact hBridge32
theorem q11EdgeS005G000082E0LogH0_exact : hsum (q11EdgeS005G000082E0LogY ^ 2) 0 6 = q11EdgeS005G000082E0LogH0 := by
  have hBridge1 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge8 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082E0LogH0 = N3.frac (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716) (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791) := by simp only [q11EdgeS005G000082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082E0LogH1 = N3.frac (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133) (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039) := by simp only [q11EdgeS005G000082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8558241754673466328225 : Int) * (3320958820541812451543855020913715432399316704368301631449677798787766684157793667770544858706424133 : Int) * (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) = (28421568443512086168696442938934128418330487137194959239228780005243967111778257676858413679061933810874516166071039053925 : Int) * 4437394870260579526263969 * 9951344895879206708124021316746911888255348131477706212381332689142898020059530302922282512949773039 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH1) = N3.frac (28421568443512086168696442938934128418330487137194959239228780005243967111778257676858413679061933810874516166071039053925) (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 + (28421568443512086168696442938934128418330487137194959239228780005243967111778257676858413679061933810874516166071039053925 : Int) * 1) * (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) = (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716 : Int) * 1 * 44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH1)) = N3.frac (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716) (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716 : Int) * 44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 = (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716 : Int) * 44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082E0LogY ^ 2) * q11EdgeS005G000082E0LogH1)) = q11EdgeS005G000082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 0 5 q11EdgeS005G000082E0LogH1 q11EdgeS005G000082E0LogH0 q11EdgeS005G000082E0LogH1_exact hBridge32
theorem q11EdgeS005G000082E0LogP0_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082E0LogP0 := by
  have hBridge1 : q11EdgeS005G000082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082E0LogP1_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082E0LogP1 := by
  have hBridge1 : q11EdgeS005G000082E0LogP1 = N3.frac (8558241754673466328225) (4437394870260579526263969) := by simp only [q11EdgeS005G000082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge10 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8558241754673466328225 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 1 * 4437394870260579526263969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogP0 * (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8558241754673466328225 : Int) * 4437394870260579526263969 = (8558241754673466328225 : Int) * 4437394870260579526263969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E0LogP0 * (q11EdgeS005G000082E0LogY ^ 2)) = q11EdgeS005G000082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 0 q11EdgeS005G000082E0LogP0 q11EdgeS005G000082E0LogP1 q11EdgeS005G000082E0LogP0_exact hBridge19
theorem q11EdgeS005G000082E0LogP2_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082E0LogP2 := by
  have hBridge1 : q11EdgeS005G000082E0LogP2 = N3.frac (73243501931436371816710084308552863431650625) (19690473234614905406209434302386014509867067632961) := by simp only [q11EdgeS005G000082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0LogP1 = N3.frac (8558241754673466328225) (4437394870260579526263969) := by simp only [q11EdgeS005G000082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge10 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge9.trans hBridge8
  have hInt11 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19690473234614905406209434302386014509867067632961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8558241754673466328225 : Int) * (8558241754673466328225 : Int) * (19690473234614905406209434302386014509867067632961 : Int) = (73243501931436371816710084308552863431650625 : Int) * 4437394870260579526263969 * 4437394870260579526263969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogP1 * (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (73243501931436371816710084308552863431650625) (19690473234614905406209434302386014509867067632961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19690473234614905406209434302386014509867067632961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19690473234614905406209434302386014509867067632961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73243501931436371816710084308552863431650625 : Int) * 19690473234614905406209434302386014509867067632961 = (73243501931436371816710084308552863431650625 : Int) * 19690473234614905406209434302386014509867067632961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E0LogP1 * (q11EdgeS005G000082E0LogY ^ 2)) = q11EdgeS005G000082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 1 q11EdgeS005G000082E0LogP1 q11EdgeS005G000082E0LogP2 q11EdgeS005G000082E0LogP1_exact hBridge19
theorem q11EdgeS005G000082E0LogP3_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082E0LogP3 := by
  have hBridge1 : q11EdgeS005G000082E0LogP3 = N3.frac (626835596488125434788142227469932948315623388913819869669776390625) (87374404924283421862438323291562683358245276789821000981032019332491082209) := by simp only [q11EdgeS005G000082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0LogP2 = N3.frac (73243501931436371816710084308552863431650625) (19690473234614905406209434302386014509867067632961) := by simp only [q11EdgeS005G000082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge10 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge9.trans hBridge8
  have hInt11 : (19690473234614905406209434302386014509867067632961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (87374404924283421862438323291562683358245276789821000981032019332491082209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73243501931436371816710084308552863431650625 : Int) * (8558241754673466328225 : Int) * (87374404924283421862438323291562683358245276789821000981032019332491082209 : Int) = (626835596488125434788142227469932948315623388913819869669776390625 : Int) * 19690473234614905406209434302386014509867067632961 * 4437394870260579526263969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogP2 * (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (626835596488125434788142227469932948315623388913819869669776390625) (87374404924283421862438323291562683358245276789821000981032019332491082209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87374404924283421862438323291562683358245276789821000981032019332491082209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (87374404924283421862438323291562683358245276789821000981032019332491082209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (626835596488125434788142227469932948315623388913819869669776390625 : Int) * 87374404924283421862438323291562683358245276789821000981032019332491082209 = (626835596488125434788142227469932948315623388913819869669776390625 : Int) * 87374404924283421862438323291562683358245276789821000981032019332491082209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E0LogP2 * (q11EdgeS005G000082E0LogY ^ 2)) = q11EdgeS005G000082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 2 q11EdgeS005G000082E0LogP2 q11EdgeS005G000082E0LogP3 q11EdgeS005G000082E0LogP2_exact hBridge19
theorem q11EdgeS005G000082E0LogP4_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082E0LogP4 := by
  have hBridge1 : q11EdgeS005G000082E0LogP4 = N3.frac (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625) (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521) := by simp only [q11EdgeS005G000082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0LogP3 = N3.frac (626835596488125434788142227469932948315623388913819869669776390625) (87374404924283421862438323291562683358245276789821000981032019332491082209) := by simp only [q11EdgeS005G000082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge10 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge9.trans hBridge8
  have hInt11 : (87374404924283421862438323291562683358245276789821000981032019332491082209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (626835596488125434788142227469932948315623388913819869669776390625 : Int) * (8558241754673466328225 : Int) * (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 : Int) = (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625 : Int) * 87374404924283421862438323291562683358245276789821000981032019332491082209 * 4437394870260579526263969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogP3 * (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625) (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625 : Int) * 387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 = (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625 : Int) * 387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E0LogP3 * (q11EdgeS005G000082E0LogY ^ 2)) = q11EdgeS005G000082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 3 q11EdgeS005G000082E0LogP3 q11EdgeS005G000082E0LogP4 q11EdgeS005G000082E0LogP3_exact hBridge19
theorem q11EdgeS005G000082E0LogP5_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082E0LogP5 := by
  have hBridge1 : q11EdgeS005G000082E0LogP5 = N3.frac (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625) (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849) := by simp only [q11EdgeS005G000082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0LogP4 = N3.frac (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625) (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521) := by simp only [q11EdgeS005G000082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge10 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge9.trans hBridge8
  have hInt11 : (387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5364610575180323528760868496603747764558340531830305498376439936675841505301012062890625 : Int) * (8558241754673466328225 : Int) * (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 : Int) = (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625 : Int) * 387714736203085975641195635717412151490468109018611930352519455421151870911410271542426591413627521 * 4437394870260579526263969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogP4 * (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625) (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625 : Int) * 1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 = (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625 : Int) * 1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E0LogP4 * (q11EdgeS005G000082E0LogY ^ 2)) = q11EdgeS005G000082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 4 q11EdgeS005G000082E0LogP4 q11EdgeS005G000082E0LogP5 q11EdgeS005G000082E0LogP4_exact hBridge19
theorem q11EdgeS005G000082E0LogP6_exact : (q11EdgeS005G000082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082E0LogP6 := by
  have hBridge1 : q11EdgeS005G000082E0LogP6 = N3.frac (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625) (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681) := by simp only [q11EdgeS005G000082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082E0LogP5 = N3.frac (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625) (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849) := by simp only [q11EdgeS005G000082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge10 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge9.trans hBridge8
  have hInt11 : (1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45911634222071085489493582453119558601997153198231843945551977058703912436753664265725350277527631998525390625 : Int) * (8558241754673466328225 : Int) * (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 : Int) = (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625 : Int) * 1720443381552007508764546329069456157432008740004505255850040721319751506715840256431845258853087677825358804271598889090849 * 4437394870260579526263969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082E0LogP5 * (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625) (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625 : Int) * 7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 = (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625 : Int) * 7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082E0LogP5 * (q11EdgeS005G000082E0LogY ^ 2)) = q11EdgeS005G000082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0LogY ^ 2) 5 q11EdgeS005G000082E0LogP5 q11EdgeS005G000082E0LogP6 q11EdgeS005G000082E0LogP5_exact hBridge19
def q11EdgeS005G000082E0LogPositive : QI := ⟨((713805546103 : Rat) / 549755813888), ((1427611092209 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082E0LogPositive_exact : logPos q11EdgeS005G000082E0LogArgument q11EdgeS005G000082E0LogK = q11EdgeS005G000082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082E0LogArgument q11EdgeS005G000082E0LogK q11EdgeS005G000082E0LogDown q11EdgeS005G000082E0LogUp q11EdgeS005G000082E0LogY q11EdgeS005G000082E0LogH0 q11EdgeS005G000082E0LogP6 q11EdgeS005G000082E0LogPositive
    q11EdgeS005G000082E0LogDown_exact q11EdgeS005G000082E0LogUp_exact q11EdgeS005G000082E0LogY_exact q11EdgeS005G000082E0LogH0_exact q11EdgeS005G000082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E0LogDown = N3.frac (1007000862161) (1099511627776) := by simp only [q11EdgeS005G000082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082E0LogUp = N3.frac (503500431081) (549755813888) := by simp only [q11EdgeS005G000082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082E0LogY = N3.frac (-92510765615) (2106512489937) := by simp only [q11EdgeS005G000082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082E0LogH0 = N3.frac (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716) (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791) := by simp only [q11EdgeS005G000082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082E0LogP6 = N3.frac (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625) (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681) := by simp only [q11EdgeS005G000082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1007000862161 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2106512489937 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-92510765615 : Int) * 1 < (0 : Int) * 2106512489937 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082E0LogY) = N3.frac (92510765615) (2106512489937) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92510765615) (2106512489937))
  have hInt18 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-92510765615 : Int) * (44186468361611704811125385555721642169173221480586163192723607293878865972818344839427553390908312331328417159137109192385716 : Int) * (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) = (-4087724017955673487422588387521871360895284070724989815934193707841332194213396860412527202519217354038737421397877264145456915549955340 : Int) * 2106512489937 * 44158046793168192724956689112782708040754890993448968233484378513873622005706566581750694977229250397517542642971038153331791 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0) = N3.frac (-4087724017955673487422588387521871360895284070724989815934193707841332194213396860412527202519217354038737421397877264145456915549955340) (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4087724017955673487422588387521871360895284070724989815934193707841332194213396860412527202519217354038737421397877264145456915549955340 : Int) * (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) = (-8175448035911346974845176775043742721790568141449979631868387415682664388426793720825054405038434708077474842795754528290913831099910680 : Int) * 1 * 93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) = N3.frac (-8175448035911346974845176775043742721790568141449979631868387415682664388426793720825054405038434708077474842795754528290913831099910680) (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16081720150224844637001442635418727509062052555591405714957271913744358202169474851602261220297033875220363282724015852084634277796100556484013101739803547550097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92510765615 : Int) * (392922865024624011914634973864878873771065621618862142743551048145332019349999852917650846653264910426234983529061069688652587890625 : Int) * (16081720150224844637001442635418727509062052555591405714957271913744358202169474851602261220297033875220363282724015852084634277796100556484013101739803547550097 : Int) = (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * 2106512489937 * 7634286635872643078922080898457344824793735393210704886316409318599526551699318442854007612457515670749802565842490406374334468530819690511996319681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) = N3.frac (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375) (16081720150224844637001442635418727509062052555591405714957271913744358202169474851602261220297033875220363282724015852084634277796100556484013101739803547550097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2106512489937 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-92510765615 : Int) * (-92510765615 : Int) * (4437394870260579526263969 : Int) = (8558241754673466328225 : Int) * 2106512489937 * 2106512489937 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) = N3.frac (8558241754673466328225) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082E0LogY ^ 2) = (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogY) := pow_two q11EdgeS005G000082E0LogY
  have hBridge39 : (q11EdgeS005G000082E0LogY ^ 2) = N3.frac (8558241754673466328225) (4437394870260579526263969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4437394870260579526263969 - (8558241754673466328225 : Int) * 1) * (4437394870260579526263969 : Int) = (4428836628505906059935744 : Int) * 1 * 4437394870260579526263969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2)) = N3.frac (4428836628505906059935744) (4437394870260579526263969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16081720150224844637001442635418727509062052555591405714957271913744358202169474851602261220297033875220363282724015852084634277796100556484013101739803547550097 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4437394870260579526263969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16050703922708327559266390144722059765926584080119288044508122964839886660702502656621641373706477593023235989910169862214851364625712046321265807215829473820672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4428836628505906059935744 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * 4437394870260579526263969 * (16050703922708327559266390144722059765926584080119288044508122964839886660702502656621641373706477593023235989910169862214851364625712046321265807215829473820672 : Int) = (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * 16081720150224844637001442635418727509062052555591405714957271913744358202169474851602261220297033875220363282724015852084634277796100556484013101739803547550097 * (4428836628505906059935744 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))) = N3.frac (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375) (16050703922708327559266390144722059765926584080119288044508122964839886660702502656621641373706477593023235989910169862214851364625712046321265807215829473820672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16050703922708327559266390144722059765926584080119288044508122964839886660702502656621641373706477593023235989910169862214851364625712046321265807215829473820672 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * (8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 : Int) = (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * 1 * 16050703922708327559266390144722059765926584080119288044508122964839886660702502656621641373706477593023235989910169862214851364625712046321265807215829473820672 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2)))) = N3.frac (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375) (8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G000082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G000082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G000082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((503500431081 : Int) * 1099511627776 - (1007000862161 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082E0LogUp - q11EdgeS005G000082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1007000862161 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1007000862161 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1007000862161 : Int) = (1 : Int) * 1099511627776 * (1007000862161 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082E0LogUp - q11EdgeS005G000082E0LogDown) / q11EdgeS005G000082E0LogDown) = N3.frac (1) (1007000862161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-8175448035911346974845176775043742721790568141449979631868387415682664388426793720825054405038434708077474842795754528290913831099910680 : Int) * 8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 - (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * 93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167) * (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) = (-7758797939119466445645968638623569234848694394513151867961832665037605645132579140362787923421482596670551940054960773040199121888871611919423709927812569312965 : Int) * 93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 * 8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) = N3.frac (-7758797939119466445645968638623569234848694394513151867961832665037605645132579140362787923421482596670551940054960773040199121888871611919423709927812569312965) (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7758797939119466445645968638623569234848694394513151867961832665037605645132579140362787923421482596670551940054960773040199121888871611919423709927812569312965 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696) * (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 : Int) = (54655887570946493618379066439097058328339987127972038889509562560427100392054192532447821027958471164666383997545964669550230655468649053456515294685068799170404822235884345207 : Int) * 88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogK : Rat) * L2.lo)) = N3.frac (54655887570946493618379066439097058328339987127972038889509562560427100392054192532447821027958471164666383997545964669550230655468649053456515294685068799170404822235884345207) (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-8175448035911346974845176775043742721790568141449979631868387415682664388426793720825054405038434708077474842795754528290913831099910680 : Int) * 8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 + (36349595071067273169735763455495460171800222890366832550345324067760390898442481043549271371146497302945394308170354158988120583512796630859375 : Int) * 93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167) * (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) = (-7758797939119465645954877075143559500661898373613028088356929076967289537535449649634188157686899638586581774832020108241524342141080114180770872646286690406715 : Int) * 93019477101031287697878804183451521729768296299721201628860794560652907190185695593114931341063387772142725796482497391752777451909687167 * 8025351961354163779633195072361029882963292040059644022254061482419943330351251328310820686853238796511617994955084931107425682312856023160632903607914736910336 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) = N3.frac (-7758797939119465645954877075143559500661898373613028088356929076967289537535449649634188157686899638586581774832020108241524342141080114180770872646286690406715) (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1007000862161 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7758797939119465645954877075143559500661898373613028088356929076967289537535449649634188157686899638586581774832020108241524342141080114180770872646286690406715 : Int) * 1007000862161 + (1 : Int) * 88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696) * (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) = (-7758797939031800505941539416219273711213228252602386567219936446129066021951542045566164390338359671783384845586180900274763116310537453585983767191945740734779 : Int) * 88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 * 1007000862161 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogUp - q11EdgeS005G000082E0LogDown) / q11EdgeS005G000082E0LogDown)) = N3.frac (-7758797939031800505941539416219273711213228252602386567219936446129066021951542045566164390338359671783384845586180900274763116310537453585983767191945740734779) (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7758797939031800505941539416219273711213228252602386567219936446129066021951542045566164390338359671783384845586180900274763116310537453585983767191945740734779 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696) * (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 : Int) = (54655887570988295996023122266025238606539848861171496038141177552468617550405435764893472218883521163002224770927937519533775768778197444234963069451394588186994904346944546953 : Int) * 88278871574895801575965145795971328712596212440656084244794676306619376633863764611419027555385626761627797944505934242181682505441416254766961939687062106013696 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogUp - q11EdgeS005G000082E0LogDown) / q11EdgeS005G000082E0LogDown)) + ((q11EdgeS005G000082E0LogK : Rat) * L2.hi)) = N3.frac (54655887570988295996023122266025238606539848861171496038141177552468617550405435764893472218883521163002224770927937519533775768778197444234963069451394588186994904346944546953) (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1427611092206 : Int) * 42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 ≤ (54655887570946493618379066439097058328339987127972038889509562560427100392054192532447821027958471164666383997545964669550230655468649053456515294685068799170404822235884345207 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (54655887570946493618379066439097058328339987127972038889509562560427100392054192532447821027958471164666383997545964669550230655468649053456515294685068799170404822235884345207 : Int) * 1099511627776 < ((1427611092206 : Int)+1) * 42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogK : Rat) * L2.lo))) = N3.frac (1427611092206) 1099511627776 := root129_rdn_cert (1427611092206 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1427611092209 : Int)-1) * 42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 < (54655887570988295996023122266025238606539848861171496038141177552468617550405435764893472218883521163002224770927937519533775768778197444234963069451394588186994904346944546953 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (54655887570988295996023122266025238606539848861171496038141177552468617550405435764893472218883521163002224770927937519533775768778197444234963069451394588186994904346944546953 : Int) * 1099511627776 ≤ (1427611092209 : Int) * 42094646251151943958265850923524536472604852886512796518704736855802238766605264955243600633328259831251048061612097855654565098496158721335869760364085248000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogUp - q11EdgeS005G000082E0LogDown) / q11EdgeS005G000082E0LogDown)) + ((q11EdgeS005G000082E0LogK : Rat) * L2.hi))) = N3.frac (1427611092209) 1099511627776 := root129_rup_cert (1427611092209 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082E0LogPositive.lo = N3.frac (713805546103) (549755813888) := by simp only [q11EdgeS005G000082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082E0LogPositive.hi = N3.frac (1427611092209) (1099511627776) := by simp only [q11EdgeS005G000082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1427611092206 : Int) * 549755813888 = (713805546103 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogK : Rat) * L2.lo))) = q11EdgeS005G000082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1427611092209 : Int) * 1099511627776 = (1427611092209 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082E0LogY * q11EdgeS005G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082E0LogY) * q11EdgeS005G000082E0LogP6) / ((1 : Rat) - (q11EdgeS005G000082E0LogY ^ 2))))) + ((q11EdgeS005G000082E0LogUp - q11EdgeS005G000082E0LogDown) / q11EdgeS005G000082E0LogDown)) + ((q11EdgeS005G000082E0LogK : Rat) * L2.hi))) = q11EdgeS005G000082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082E0LogValue : QI := ⟨((713805546103 : Rat) / 549755813888), ((1427611092209 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082E0LogValue_exact : logI q11EdgeS005G000082E0LogArgument = q11EdgeS005G000082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082E0LogArgument q11EdgeS005G000082E0LogK q11EdgeS005G000082E0LogPositive q11EdgeS005G000082E0LogValue q11EdgeS005G000082E0LogK_exact q11EdgeS005G000082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E0LogArgument = N3.frac (773818778903742177755490562051056840353521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (773818778903742177755490562051056840353521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082E0LogPositive.lo = N3.frac (713805546103) (549755813888) := by simp only [q11EdgeS005G000082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082E0LogPositive.hi = N3.frac (1427611092209) (1099511627776) := by simp only [q11EdgeS005G000082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082E0LogValue.lo = N3.frac (713805546103) (549755813888) := by simp only [q11EdgeS005G000082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082E0LogValue.hi = N3.frac (1427611092209) (1099511627776) := by simp only [q11EdgeS005G000082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (713805546103 : Int) * 549755813888 = (713805546103 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082E0LogPositive.lo = q11EdgeS005G000082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1427611092209 : Int) * 1099511627776 = (1427611092209 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082E0LogPositive.hi = q11EdgeS005G000082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082E0AtanMagnitude : Rat := ((729906436926884815961 : Rat) / 490973901787500000000)
def q11EdgeS005G000082E0AtanReduced : Rat := ((490973901787500000000 : Rat) / 729906436926884815961)
def q11EdgeS005G000082E0AtanRatio : Rat := ((-225823703630654447883 : Rat) / 4392547453070039263844)
def q11EdgeS005G000082E0AtanDown : Rat := ((-3532912715 : Rat) / 68719476736)
def q11EdgeS005G000082E0AtanUp : Rat := ((-56526603439 : Rat) / 1099511627776)
def q11EdgeS005G000082E0AtanIndex : Nat := 3
theorem q11EdgeS005G000082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082E0AtanArgument = q11EdgeS005G000082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082E0AtanArgument = N3.frac (729906436926884815961) (490973901787500000000) := by simp only [q11EdgeS005G000082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (729906436926884815961 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082E0AtanMagnitude = N3.frac (729906436926884815961) (490973901787500000000) := by simp only [q11EdgeS005G000082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (729906436926884815961 : Int) * 490973901787500000000 = (729906436926884815961 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082E0AtanArgument = q11EdgeS005G000082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082E0AtanMagnitude = q11EdgeS005G000082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G000082E0AtanMagnitude = N3.frac (729906436926884815961) (490973901787500000000) := by simp only [q11EdgeS005G000082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 490973901787500000000 < (729906436926884815961 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 490973901787500000000 * (729906436926884815961 : Int) = (490973901787500000000 : Int) * 1 * (729906436926884815961 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082E0AtanMagnitude) = N3.frac (490973901787500000000) (729906436926884815961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082E0AtanReduced = N3.frac (490973901787500000000) (729906436926884815961) := by simp only [q11EdgeS005G000082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (490973901787500000000 : Int) * 729906436926884815961 = (490973901787500000000 : Int) * 729906436926884815961 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082E0AtanMagnitude) = q11EdgeS005G000082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082E0AtanIndex_exact : atIdx q11EdgeS005G000082E0AtanReduced = q11EdgeS005G000082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G000082E0AtanReduced = N3.frac (490973901787500000000) (729906436926884815961) := by simp only [q11EdgeS005G000082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (729906436926884815961 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 729906436926884815961 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (729906436926884815961 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 729906436926884815961 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (729906436926884815961 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 729906436926884815961 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082E0AtanIndex]
theorem q11EdgeS005G000082E0AtanRatio_exact : (q11EdgeS005G000082E0AtanReduced - (q11EdgeS005G000082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082E0AtanReduced * ((q11EdgeS005G000082E0AtanIndex : Rat) / 4)) = q11EdgeS005G000082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G000082E0AtanReduced = N3.frac (490973901787500000000) (729906436926884815961) := by simp only [q11EdgeS005G000082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2919625747707539263844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((490973901787500000000 : Int) * 4 - (3 : Int) * 729906436926884815961) * (2919625747707539263844 : Int) = (-225823703630654447883 : Int) * 729906436926884815961 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082E0AtanReduced - ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-225823703630654447883) (2919625747707539263844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (490973901787500000000 : Int) * (3 : Int) * (729906436926884815961 : Int) = (368230426340625000000 : Int) * 729906436926884815961 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082E0AtanReduced * ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (368230426340625000000) (729906436926884815961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 729906436926884815961 + (368230426340625000000 : Int) * 1) * (729906436926884815961 : Int) = (1098136863267509815961 : Int) * 1 * 729906436926884815961 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082E0AtanReduced * ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1098136863267509815961) (729906436926884815961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2919625747707539263844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (729906436926884815961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4392547453070039263844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1098136863267509815961 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-225823703630654447883 : Int) * 729906436926884815961 * (4392547453070039263844 : Int) = (-225823703630654447883 : Int) * 2919625747707539263844 * (1098136863267509815961 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082E0AtanReduced - ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082E0AtanReduced * ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-225823703630654447883) (4392547453070039263844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082E0AtanRatio = N3.frac (-225823703630654447883) (4392547453070039263844) := by simp only [q11EdgeS005G000082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4392547453070039263844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4392547453070039263844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-225823703630654447883 : Int) * 4392547453070039263844 = (-225823703630654447883 : Int) * 4392547453070039263844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082E0AtanReduced - ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082E0AtanReduced * ((q11EdgeS005G000082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082E0AtanDown_exact : rdn q11EdgeS005G000082E0AtanRatio = q11EdgeS005G000082E0AtanDown := by
  have hBridge1 : q11EdgeS005G000082E0AtanRatio = N3.frac (-225823703630654447883) (4392547453070039263844) := by simp only [q11EdgeS005G000082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4392547453070039263844 : Nat) := by decide +kernel
  have hInt3 : (-56526603440 : Int) * 4392547453070039263844 ≤ (-225823703630654447883 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-225823703630654447883 : Int) * 1099511627776 < ((-56526603440 : Int)+1) * 4392547453070039263844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082E0AtanRatio) = N3.frac (-56526603440) 1099511627776 := root129_rdn_cert (-56526603440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56526603440 : Int) * 68719476736 = (-3532912715 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082E0AtanRatio) = q11EdgeS005G000082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082E0AtanUp_exact : rup q11EdgeS005G000082E0AtanRatio = q11EdgeS005G000082E0AtanUp := by
  have hBridge1 : q11EdgeS005G000082E0AtanRatio = N3.frac (-225823703630654447883) (4392547453070039263844) := by simp only [q11EdgeS005G000082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4392547453070039263844 : Nat) := by decide +kernel
  have hInt3 : ((-56526603439 : Int)-1) * 4392547453070039263844 < (-225823703630654447883 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-225823703630654447883 : Int) * 1099511627776 ≤ (-56526603439 : Int) * 4392547453070039263844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082E0AtanRatio) = N3.frac (-56526603439) 1099511627776 := root129_rup_cert (-56526603439 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082E0AtanUp = N3.frac (-56526603439) (1099511627776) := by simp only [q11EdgeS005G000082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56526603439 : Int) * 1099511627776 = (-56526603439 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082E0AtanRatio) = q11EdgeS005G000082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082E0AtanH0 : Rat := ((1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS005G000082E0AtanH1 : Rat := ((114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551 : Rat) / (693 * 2 ^ 288))
def q11EdgeS005G000082E0AtanH2 : Rat := ((72843919416619570555204274046715411622819772382051556606290859458573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G000082E0AtanH3 : Rat := ((2203245048606106492729352215717528336406585359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G000082E0AtanH4 : Rat := ((51833698061299819309631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G000082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082E0AtanP1 : Rat := ((12481472251808671225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G000082E0AtanP2 : Rat := ((155787149572669821911693304100143000625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G000082E0AtanP3 : Rat := ((1944452984579645475260100878954300253483773319865594515625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G000082E0AtanP4 : Rat := ((24269635971977399075871584144673101482387533475679098484589250574178750390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G000082E0AtanP5 : Rat := ((302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G000082E0AtanP6 : Rat := ((3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G000082E0AtanH6_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 6 0 = q11EdgeS005G000082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082E0AtanH5_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 5 1 = q11EdgeS005G000082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12481472251808671225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH6)) = q11EdgeS005G000082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E0AtanDown ^ 2) 5 0 q11EdgeS005G000082E0AtanH6 q11EdgeS005G000082E0AtanH5 q11EdgeS005G000082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b78a9526a7f807fd : q11EdgeS005G000082E0AtanH4 = N3.frac (51833698061299819309631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanH4_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 4 2 = q11EdgeS005G000082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH4 = N3.frac (51833698061299819309631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b78a9526a7f807fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12481472251808671225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-12481472251808671225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH5) = N3.frac (-12481472251808671225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-12481472251808671225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51833698061299819309631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH5)) = N3.frac (51833698061299819309631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51833698061299819309631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51833698061299819309631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH5)) = q11EdgeS005G000082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E0AtanDown ^ 2) 4 1 q11EdgeS005G000082E0AtanH5 q11EdgeS005G000082E0AtanH4 q11EdgeS005G000082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ae30d79ea0f52cd : q11EdgeS005G000082E0AtanH3 = N3.frac (2203245048606106492729352215717528336406585359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanH3_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 3 3 = q11EdgeS005G000082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH3 = N3.frac (2203245048606106492729352215717528336406585359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4ae30d79ea0f52cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E0AtanH4 = N3.frac (51833698061299819309631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b78a9526a7f807fd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12481472251808671225 : Int) * (51833698061299819309631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-646960864060742611811984753522778955067975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH4) = N3.frac (-646960864060742611811984753522778955067975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-646960864060742611811984753522778955067975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2203245048606106492729352215717528336406585359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH4)) = N3.frac (2203245048606106492729352215717528336406585359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2203245048606106492729352215717528336406585359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2203245048606106492729352215717528336406585359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH4)) = q11EdgeS005G000082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E0AtanDown ^ 2) 3 2 q11EdgeS005G000082E0AtanH4 q11EdgeS005G000082E0AtanH3 q11EdgeS005G000082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d290bb8445a737be : q11EdgeS005G000082E0AtanH2 = N3.frac (72843919416619570555204274046715411622819772382051556606290859458573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanH2_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 2 4 = q11EdgeS005G000082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH2 = N3.frac (72843919416619570555204274046715411622819772382051556606290859458573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d290bb8445a737be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E0AtanH3 = N3.frac (2203245048606106492729352215717528336406585359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4ae30d79ea0f52cd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12481472251808671225 : Int) * (2203245048606106492729352215717528336406585359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-27499741938111965290583827613639594834905746105795498589329594775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH3) = N3.frac (-27499741938111965290583827613639594834905746105795498589329594775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-27499741938111965290583827613639594834905746105795498589329594775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72843919416619570555204274046715411622819772382051556606290859458573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH3)) = N3.frac (72843919416619570555204274046715411622819772382051556606290859458573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72843919416619570555204274046715411622819772382051556606290859458573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72843919416619570555204274046715411622819772382051556606290859458573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH3)) = q11EdgeS005G000082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E0AtanDown ^ 2) 2 3 q11EdgeS005G000082E0AtanH3 q11EdgeS005G000082E0AtanH2 q11EdgeS005G000082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b32c3fbfa6e97e8 : q11EdgeS005G000082E0AtanH1 = N3.frac (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanH1_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 1 5 = q11EdgeS005G000082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH1 = N3.frac (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b32c3fbfa6e97e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E0AtanH2 = N3.frac (72843919416619570555204274046715411622819772382051556606290859458573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d290bb8445a737be
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12481472251808671225 : Int) * (72843919416619570555204274046715411622819772382051556606290859458573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-181839871782304811931351568726105771656572185300823515503837978932217171116498012932385 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH2) = N3.frac (-181839871782304811931351568726105771656572185300823515503837978932217171116498012932385) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-181839871782304811931351568726105771656572185300823515503837978932217171116498012932385 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH2)) = N3.frac (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH2)) = q11EdgeS005G000082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E0AtanDown ^ 2) 1 4 q11EdgeS005G000082E0AtanH2 q11EdgeS005G000082E0AtanH1 q11EdgeS005G000082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a907269287f52933 : q11EdgeS005G000082E0AtanH0 = N3.frac (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanH0_exact : hsum (-q11EdgeS005G000082E0AtanDown ^ 2) 0 6 = q11EdgeS005G000082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge8 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (-12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082E0AtanH0 = N3.frac (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a907269287f52933
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082E0AtanH1 = N3.frac (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b32c3fbfa6e97e8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12481472251808671225 : Int) * (114699827738878409525961947753189508291548798648886499213243340683387626638778711735203551 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-1431622717210045392566195898520757962078258505475737556129303478654977067102192300236294994965992232211519975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH1) = N3.frac (-1431622717210045392566195898520757962078258505475737556129303478654977067102192300236294994965992232211519975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-1431622717210045392566195898520757962078258505475737556129303478654977067102192300236294994965992232211519975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH1)) = N3.frac (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082E0AtanDown ^ 2)) * q11EdgeS005G000082E0AtanH1)) = q11EdgeS005G000082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082E0AtanDown ^ 2) 0 5 q11EdgeS005G000082E0AtanH1 q11EdgeS005G000082E0AtanH0 q11EdgeS005G000082E0AtanH1_exact hBridge33
theorem q11EdgeS005G000082E0AtanP0_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dff44d6f12af6780 : q11EdgeS005G000082E0AtanP1 = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanP1_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP1 = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dff44d6f12af6780
  have hBridge2 : q11EdgeS005G000082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge10 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12481472251808671225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E0AtanP0 * (q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12481472251808671225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (12481472251808671225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E0AtanP0 * (q11EdgeS005G000082E0AtanDown ^ 2)) = q11EdgeS005G000082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0AtanDown ^ 2) 0 q11EdgeS005G000082E0AtanP0 q11EdgeS005G000082E0AtanP1 q11EdgeS005G000082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2ca3ae812f44e8a9 : q11EdgeS005G000082E0AtanP2 = N3.frac (155787149572669821911693304100143000625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanP2_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP2 = N3.frac (155787149572669821911693304100143000625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2ca3ae812f44e8a9
  have hBridge2 : q11EdgeS005G000082E0AtanP1 = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dff44d6f12af6780
  have hBridge3 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge10 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12481472251808671225 : Int) * (12481472251808671225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (155787149572669821911693304100143000625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E0AtanP1 * (q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (155787149572669821911693304100143000625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155787149572669821911693304100143000625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (155787149572669821911693304100143000625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E0AtanP1 * (q11EdgeS005G000082E0AtanDown ^ 2)) = q11EdgeS005G000082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0AtanDown ^ 2) 1 q11EdgeS005G000082E0AtanP1 q11EdgeS005G000082E0AtanP2 q11EdgeS005G000082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96d2e912a37f7016 : q11EdgeS005G000082E0AtanP3 = N3.frac (1944452984579645475260100878954300253483773319865594515625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanP3_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP3 = N3.frac (1944452984579645475260100878954300253483773319865594515625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_96d2e912a37f7016
  have hBridge2 : q11EdgeS005G000082E0AtanP2 = N3.frac (155787149572669821911693304100143000625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2ca3ae812f44e8a9
  have hBridge3 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge10 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155787149572669821911693304100143000625 : Int) * (12481472251808671225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1944452984579645475260100878954300253483773319865594515625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E0AtanP2 * (q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (1944452984579645475260100878954300253483773319865594515625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1944452984579645475260100878954300253483773319865594515625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1944452984579645475260100878954300253483773319865594515625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E0AtanP2 * (q11EdgeS005G000082E0AtanDown ^ 2)) = q11EdgeS005G000082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0AtanDown ^ 2) 2 q11EdgeS005G000082E0AtanP2 q11EdgeS005G000082E0AtanP3 q11EdgeS005G000082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e3bf0c817fdcfee0 : q11EdgeS005G000082E0AtanP4 = N3.frac (24269635971977399075871584144673101482387533475679098484589250574178750390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanP4_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP4 = N3.frac (24269635971977399075871584144673101482387533475679098484589250574178750390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e3bf0c817fdcfee0
  have hBridge2 : q11EdgeS005G000082E0AtanP3 = N3.frac (1944452984579645475260100878954300253483773319865594515625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_96d2e912a37f7016
  have hBridge3 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge10 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1944452984579645475260100878954300253483773319865594515625 : Int) * (12481472251808671225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (24269635971977399075871584144673101482387533475679098484589250574178750390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E0AtanP3 * (q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (24269635971977399075871584144673101482387533475679098484589250574178750390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24269635971977399075871584144673101482387533475679098484589250574178750390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (24269635971977399075871584144673101482387533475679098484589250574178750390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E0AtanP3 * (q11EdgeS005G000082E0AtanDown ^ 2)) = q11EdgeS005G000082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0AtanDown ^ 2) 3 q11EdgeS005G000082E0AtanP3 q11EdgeS005G000082E0AtanP4 q11EdgeS005G000082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f993acfd888e74d9 : q11EdgeS005G000082E0AtanP5 = N3.frac (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanP5_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP5 = N3.frac (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f993acfd888e74d9
  have hBridge2 : q11EdgeS005G000082E0AtanP4 = N3.frac (24269635971977399075871584144673101482387533475679098484589250574178750390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e3bf0c817fdcfee0
  have hBridge3 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge10 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24269635971977399075871584144673101482387533475679098484589250574178750390625 : Int) * (12481472251808671225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E0AtanP4 * (q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E0AtanP4 * (q11EdgeS005G000082E0AtanDown ^ 2)) = q11EdgeS005G000082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0AtanDown ^ 2) 4 q11EdgeS005G000082E0AtanP4 q11EdgeS005G000082E0AtanP5 q11EdgeS005G000082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f9afaf3ecdc443db : q11EdgeS005G000082E0AtanP6 = N3.frac (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanP6_exact : (q11EdgeS005G000082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G000082E0AtanP6 = N3.frac (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f9afaf3ecdc443db
  have hBridge2 : q11EdgeS005G000082E0AtanP5 = N3.frac (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f993acfd888e74d9
  have hBridge3 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3532912715 : Int) * (-3532912715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12481472251808671225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082E0AtanDown ^ 2) = (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanDown) := pow_two q11EdgeS005G000082E0AtanDown
  have hBridge10 : (q11EdgeS005G000082E0AtanDown ^ 2) = N3.frac (12481472251808671225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302920787945733476416407250124147827511490338505333893736602806452926322998094431494230947265625 : Int) * (12481472251808671225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082E0AtanP5 * (q11EdgeS005G000082E0AtanDown ^ 2)) = N3.frac (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082E0AtanP5 * (q11EdgeS005G000082E0AtanDown ^ 2)) = q11EdgeS005G000082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082E0AtanDown ^ 2) 5 q11EdgeS005G000082E0AtanP5 q11EdgeS005G000082E0AtanP6 q11EdgeS005G000082E0AtanP5_exact hBridge19
def q11EdgeS005G000082E0AtanSeries : QI := ⟨((-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135 : Rat) / (9009 * 2 ^ 468)), ((-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS005G000082E0AtanShifted : QI := ⟨((1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629 : Rat) / (4295825958251953125 * 2 ^ 468)), ((1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G000082E0AtanPositive : QI := ⟨((3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629 : Rat) / (4295825958251953125 * 2 ^ 468)), ((3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G000082E0AtanValue : QI := ⟨((538024377937 : Rat) / 549755813888), ((269012188969 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_94255e6e4e9edcaf : q11EdgeS005G000082E0AtanSeries.lo = N3.frac (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e7d5a6a0188945 : q11EdgeS005G000082E0AtanSeries.hi = N3.frac (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanSeries_exact : atser q11EdgeS005G000082E0AtanRatio = q11EdgeS005G000082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082E0AtanRatio q11EdgeS005G000082E0AtanDown q11EdgeS005G000082E0AtanUp q11EdgeS005G000082E0AtanH0 q11EdgeS005G000082E0AtanP6 q11EdgeS005G000082E0AtanSeries
    q11EdgeS005G000082E0AtanDown_exact q11EdgeS005G000082E0AtanUp_exact q11EdgeS005G000082E0AtanH0_exact q11EdgeS005G000082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E0AtanDown = N3.frac (-3532912715) (68719476736) := by simp only [q11EdgeS005G000082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082E0AtanUp = N3.frac (-56526603439) (1099511627776) := by simp only [q11EdgeS005G000082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082E0AtanH0 = N3.frac (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a907269287f52933
  have hBridge7 : q11EdgeS005G000082E0AtanP6 = N3.frac (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f9afaf3ecdc443db
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3532912715 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-3532912715 : Int) * (1626108387145056381534843857676489802009269747887989932844023339793165877337321459020107110885678718968919418393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (-5744898996912912239716341080324921178086381640178324029536646168912041198149153326614487852709929257650207103051034566995 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanH0) = N3.frac (-5744898996912912239716341080324921178086381640178324029536646168912041198149153326614487852709929257650207103051034566995) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G000082E0AtanDown) = N3.frac (3532912715) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3532912715) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3532912715 : Int) * (3780897409240691004399191537436932075163377069463727403777963660632922057080904607026478731463461084230078369140625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) = N3.frac (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) / (13 : Rat)) = N3.frac (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-5744898996912912239716341080324921178086381640178324029536646168912041198149153326614487852709929257650207103051034566995 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanH0) - (((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) / (13 : Rat))) = N3.frac (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-5744898996912912239716341080324921178086381640178324029536646168912041198149153326614487852709929257650207103051034566995 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (13357580531216995744828024718331335838936030551047840776101106853457995283065083669865925052064332222384129855783377685546875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-352683740116408758688988122754028503987001994980888924957242058830553351200934291069984688679199445564287974094515943343974601587696508762341385 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanH0) + (((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) / (13 : Rat))) = N3.frac (-352683740116408758688988122754028503987001994980888924957242058830553351200934291069984688679199445564287974094515943343974601587696508762341385) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-56526603439 : Int) * 68719476736 - (-3532912715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G000082E0AtanUp - q11EdgeS005G000082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-352683740116408758688988122754028503987001994980888924957242058830553351200934291069984688679199445564287974094515943343974601587696508762341385 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanH0) + (((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G000082E0AtanUp - q11EdgeS005G000082E0AtanDown)) = N3.frac (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G000082E0AtanSeries.lo = N3.frac (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94255e6e4e9edcaf
  have hBridge53 : q11EdgeS005G000082E0AtanSeries.hi = N3.frac (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a2e7d5a6a0188945
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanH0) - (((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) / (13 : Rat))) = q11EdgeS005G000082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G000082E0AtanDown * q11EdgeS005G000082E0AtanH0) + (((-q11EdgeS005G000082E0AtanDown) * q11EdgeS005G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G000082E0AtanUp - q11EdgeS005G000082E0AtanDown)) = q11EdgeS005G000082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fce31e8f2a31083b : q11EdgeS005G000082E0AtanShifted.lo = N3.frac (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab5a4f698085f905 : q11EdgeS005G000082E0AtanShifted.hi = N3.frac (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanShifted_exact : atanS q11EdgeS005G000082E0AtanReduced = q11EdgeS005G000082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082E0AtanReduced q11EdgeS005G000082E0AtanRatio q11EdgeS005G000082E0AtanIndex q11EdgeS005G000082E0AtanSeries q11EdgeS005G000082E0AtanShifted
    q11EdgeS005G000082E0AtanIndex_exact q11EdgeS005G000082E0AtanRatio_exact q11EdgeS005G000082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082E0AtanSeries.lo = N3.frac (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94255e6e4e9edcaf
  have hBridge9 : q11EdgeS005G000082E0AtanSeries.hi = N3.frac (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a2e7d5a6a0188945
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-352683740116408777202594739020784606318644254588120397722580402582860666877068389962766151007405411998460096255680403568378581703457980930310135 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082E0AtanSeries.lo) = N3.frac (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-352683740110164013370404517486543020640765734709824209554226875949125638565495010229479468369707663208139925729746093989086780393044701715382281 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082E0AtanSeries.hi) = N3.frac (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082E0AtanShifted.lo = N3.frac (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fce31e8f2a31083b
  have hBridge21 : q11EdgeS005G000082E0AtanShifted.hi = N3.frac (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab5a4f698085f905
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082E0AtanSeries.lo) = q11EdgeS005G000082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082E0AtanSeries.hi) = q11EdgeS005G000082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e099c23e0fe89186 : q11EdgeS005G000082E0AtanPositive.lo = N3.frac (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f707ad887f6a0140 : q11EdgeS005G000082E0AtanPositive.hi = N3.frac (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082E0AtanPositive_exact : atanP q11EdgeS005G000082E0AtanMagnitude = q11EdgeS005G000082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082E0AtanMagnitude q11EdgeS005G000082E0AtanReduced q11EdgeS005G000082E0AtanShifted q11EdgeS005G000082E0AtanPositive
    q11EdgeS005G000082E0AtanReduced_exact q11EdgeS005G000082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E0AtanMagnitude = N3.frac (729906436926884815961) (490973901787500000000) := by simp only [q11EdgeS005G000082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 490973901787500000000 < (729906436926884815961 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082E0AtanShifted.lo = N3.frac (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fce31e8f2a31083b
  have hBridge24 : q11EdgeS005G000082E0AtanShifted.hi = N3.frac (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab5a4f698085f905
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1938678896975448581272572724720278716261289492608078475201647789386697518365743722689820696900812681092018049147692267463520451655182383027469778460845132159331 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082E0AtanShifted.hi) = N3.frac (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1938678896972470845829907437881497358873614144536614624177941977476477166240588133561347944720974284539438658313056453369889912053755166021483805430877885097629 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082E0AtanShifted.lo) = N3.frac (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082E0AtanPositive.lo = N3.frac (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e099c23e0fe89186
  have hBridge46 : q11EdgeS005G000082E0AtanPositive.hi = N3.frac (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f707ad887f6a0140
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082E0AtanShifted.hi) = q11EdgeS005G000082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082E0AtanShifted.lo) = q11EdgeS005G000082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082E0AtanValue_exact : atanI q11EdgeS005G000082E0AtanArgument = q11EdgeS005G000082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082E0AtanArgument q11EdgeS005G000082E0AtanMagnitude q11EdgeS005G000082E0AtanPositive q11EdgeS005G000082E0AtanValue
    q11EdgeS005G000082E0AtanMagnitude_exact q11EdgeS005G000082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E0AtanArgument = N3.frac (729906436926884815961) (490973901787500000000) := by simp only [q11EdgeS005G000082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (729906436926884815961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082E0AtanPositive.lo = N3.frac (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e099c23e0fe89186
  have hBridge10 : q11EdgeS005G000082E0AtanPositive.hi = N3.frac (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f707ad887f6a0140
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1076048755874 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1505674572061237143973639717011422888187561174651634502310265417644226014448884798179979612640747299263712937545648409081689568685400042538603956378624384303104 rfl
  have hInt13 : (3204179015548108132490038340449170927564345454024601870897013255991448311096169974057246906209166391833427421272955151557429082965193047745340603153260057257629 : Int) * 1099511627776 < ((1076048755874 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1768370461528324094505789375620093536808416334564389700227707184564963658857916147442847975299400681804741841029777589419917044350694675413396043621375615696895 rfl
  have hBridge14 : (rdn q11EdgeS005G000082E0AtanPositive.lo) = N3.frac (1076048755874) 1099511627776 := root129_rdn_cert (1076048755874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1076048755876 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1505684300122126279002585537876389545526431438684988743982344214186451852582992147491371528717808223055536820839342807673114028716189786841739825043739158511615 rfl
  have hInt17 : (3204179015551085867949073852455900091144417947559223304045698955447748784234015426196765606755538793114120950047291705556401896459497394743834609248407777909091 : Int) * 1099511627776 ≤ (1076048755876 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1768360733467434959476843554755126879469546070531035458555628388022737820723808798131456059222339758012917957736083190828492584319904931110260174956260841488384 rfl
  have hBridge18 : (rup q11EdgeS005G000082E0AtanPositive.hi) = N3.frac (1076048755876) 1099511627776 := root129_rup_cert (1076048755876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082E0AtanValue.lo = N3.frac (538024377937) (549755813888) := by simp only [q11EdgeS005G000082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082E0AtanValue.hi = N3.frac (269012188969) (274877906944) := by simp only [q11EdgeS005G000082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1076048755874 : Int) * 549755813888 = (538024377937 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082E0AtanPositive.lo) = q11EdgeS005G000082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1076048755876 : Int) * 274877906944 = (269012188969 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082E0AtanPositive.hi) = q11EdgeS005G000082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082E0 : EV := ⟨⟨((536957284333 : Rat) / 1099511627776), ((268478642169 : Rat) / 549755813888)⟩, ⟨((713805546103 : Rat) / 1099511627776), ((1427611092209 : Rat) / 2199023255552)⟩, ⟨((538024377937 : Rat) / 549755813888), ((269012188969 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G000082E0AtU_exact : edge q11EdgeS005G000082E0U q11EdgeS005G000082Y = q11EdgeS005G000082E0 := by
  refine q11Edge082_exact q11EdgeS005G000082E0U q11EdgeS005G000082Y q11EdgeS005G000082E0LogArgument q11EdgeS005G000082E0AtanArgument q11EdgeS005G000082E0LogValue q11EdgeS005G000082E0AtanValue q11EdgeS005G000082E0
    q11EdgeS005G000082E0LogArgument_exact q11EdgeS005G000082E0AtanArgument_exact q11EdgeS005G000082E0LogValue_exact q11EdgeS005G000082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082E0U = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (729906436926884815961 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082E0LogValue.lo = N3.frac (713805546103) (549755813888) := by simp only [q11EdgeS005G000082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082E0LogValue.hi = N3.frac (1427611092209) (1099511627776) := by simp only [q11EdgeS005G000082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (713805546103 : Int) * (1099511627776 : Int) = (713805546103 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) = N3.frac (713805546103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1427611092209 : Int) * (2199023255552 : Int) = (1427611092209 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) = N3.frac (1427611092209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082E0AtanValue.lo = N3.frac (538024377937) (549755813888) := by simp only [q11EdgeS005G000082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082E0AtanValue.hi = N3.frac (269012188969) (274877906944) := by simp only [q11EdgeS005G000082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((713805546103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-385706081673 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) - (1 : Rat)) = N3.frac (-385706081673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (729906436926884815961 : Int) * (-385706081673 : Int) * (505329271149324906164199096320000 : Int) = (-281529351774969457954517039982753 : Int) * 459594294761086445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) - (1 : Rat))) = N3.frac (-281529351774969457954517039982753) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (538024377937 : Int) * (1579153972341640331763122176 : Int) = (1650974550578258874139921875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.lo) = N3.frac (1650974550578258874139921875) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-281529351774969457954517039982753 : Int) * 1579153972341640331763122176 + (1650974550578258874139921875 : Int) * 505329271149324906164199096320000) * (505329271149324906164199096320000 : Int) = (246782504410073381770257960017247 : Int) * 505329271149324906164199096320000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.lo)) = N3.frac (246782504410073381770257960017247) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1427611092209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-771412163343 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) - (1 : Rat)) = N3.frac (-771412163343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (729906436926884815961 : Int) * (-771412163343 : Int) * (1010658542298649812328398192640000 : Int) = (-563058703547749196598253425517623 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) - (1 : Rat))) = N3.frac (-563058703547749196598253425517623) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (269012188969 : Int) * (789576986170820165881561088 : Int) = (825487275290663730513046875 : Int) * 91918858952217289 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.hi) = N3.frac (825487275290663730513046875) (789576986170820165881561088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-563058703547749196598253425517623 : Int) * 789576986170820165881561088 + (825487275290663730513046875 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (493565008824300378458446574482377 : Int) * 1010658542298649812328398192640000 * 789576986170820165881561088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.hi)) = N3.frac (493565008824300378458446574482377) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (505329271149324906164199096320000 : Nat) := by decide +kernel
  have hInt79 : (536957284333 : Int) * 505329271149324906164199096320000 ≤ (246782504410073381770257960017247 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (246782504410073381770257960017247 : Int) * 1099511627776 < ((536957284333 : Int)+1) * 505329271149324906164199096320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.lo))) = N3.frac (536957284333) 1099511627776 := root129_rdn_cert (536957284333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt83 : ((536957284338 : Int)-1) * 1010658542298649812328398192640000 < (493565008824300378458446574482377 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (493565008824300378458446574482377 : Int) * 1099511627776 ≤ (536957284338 : Int) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.hi))) = N3.frac (536957284338) 1099511627776 := root129_rup_cert (536957284338 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082E0.g.lo = N3.frac (536957284333) (1099511627776) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (536957284333 : Int) * 1099511627776 = (536957284333 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.lo))) = q11EdgeS005G000082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082E0.g.hi = N3.frac (268478642169) (549755813888) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (536957284338 : Int) * 549755813888 = (268478642169 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082E0AtanValue.hi))) = q11EdgeS005G000082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082E0.l.lo = N3.frac (713805546103) (1099511627776) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (713805546103 : Int) * 1099511627776 = (713805546103 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.lo) = q11EdgeS005G000082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082E0.l.hi = N3.frac (1427611092209) (2199023255552) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1427611092209 : Int) * 2199023255552 = (1427611092209 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082E0LogValue.hi) = q11EdgeS005G000082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082E0.a.lo = N3.frac (538024377937) (549755813888) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (538024377937 : Int) * 549755813888 = (538024377937 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082E0AtanValue.lo = q11EdgeS005G000082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082E0.a.hi = N3.frac (269012188969) (274877906944) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (269012188969 : Int) * 274877906944 = (269012188969 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082E0AtanValue.hi = q11EdgeS005G000082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082E0_exact : edge (q11EdgeS005G000082X) q11EdgeS005G000082Y = q11EdgeS005G000082E0 := by
  rw [q11EdgeS005G000082E0U_exact]
  exact q11EdgeS005G000082E0AtU_exact

end Li2Lean.P0.Q11Data
end
