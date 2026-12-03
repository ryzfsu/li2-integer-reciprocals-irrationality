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

def q11EdgeS005G000082F00U : Rat := ((959703584307428038461 : Rat) / 459594294761086445000)
def q11EdgeS005G000082F00LogArgument : Rat := ((1162086341968966332455891337279978095248521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082F00AtanArgument : Rat := ((319901194769142679487 : Rat) / 163657967262500000000)
theorem q11EdgeS005G000082F00U_exact : q11EdgeS005G000082X + frequencyEdge 0 = q11EdgeS005G000082F00U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 2 + (1 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (959703584307428038461 : Int) * 459594294761086445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X + frequencyEdge 0) = N3.frac (959703584307428038461) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082F00U = N3.frac (959703584307428038461) (459594294761086445000) := by simp only [q11EdgeS005G000082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (959703584307428038461 : Int) * 459594294761086445000 = (959703584307428038461 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X + frequencyEdge 0) = q11EdgeS005G000082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082F00LogArgument_exact : q11EdgeS005G000082F00U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082F00LogArgument := by
  have hBridge1 : q11EdgeS005G000082F00U = N3.frac (959703584307428038461) (459594294761086445000) := by simp only [q11EdgeS005G000082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (959703584307428038461 : Int) * (959703584307428038461 : Int) * (211226915776940411304742236762738025000000 : Int) = (921030969732524636760735087279978095248521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00U * q11EdgeS005G000082F00U) = N3.frac (921030969732524636760735087279978095248521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00U ^ 2) = (q11EdgeS005G000082F00U * q11EdgeS005G000082F00U) := pow_two q11EdgeS005G000082F00U
  have hBridge8 : (q11EdgeS005G000082F00U ^ 2) = N3.frac (921030969732524636760735087279978095248521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((921030969732524636760735087279978095248521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (1162086341968966332455891337279978095248521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082F00U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (1162086341968966332455891337279978095248521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082F00LogArgument = N3.frac (1162086341968966332455891337279978095248521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1162086341968966332455891337279978095248521 : Int) * 211226915776940411304742236762738025000000 = (1162086341968966332455891337279978095248521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082F00U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082F00AtanArgument_exact : q11EdgeS005G000082F00U / q11EdgeS005G000082Y = q11EdgeS005G000082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G000082F00U = N3.frac (959703584307428038461) (459594294761086445000) := by simp only [q11EdgeS005G000082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (959703584307428038461 : Int) * 91918858952217289 * (163657967262500000000 : Int) = (319901194769142679487 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00U / q11EdgeS005G000082Y) = N3.frac (319901194769142679487) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082F00AtanArgument = N3.frac (319901194769142679487) (163657967262500000000) := by simp only [q11EdgeS005G000082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319901194769142679487 : Int) * 163657967262500000000 = (319901194769142679487 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F00U / q11EdgeS005G000082Y) = q11EdgeS005G000082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082F00LogK : Int := 3
def q11EdgeS005G000082F00LogDown : Rat := ((756134369035 : Rat) / 1099511627776)
def q11EdgeS005G000082F00LogUp : Rat := ((189033592259 : Rat) / 274877906944)
def q11EdgeS005G000082F00LogY : Rat := ((-343377258741 : Rat) / 1855645996811)
theorem q11EdgeS005G000082F00LogK_exact : logRed q11EdgeS005G000082F00LogArgument = q11EdgeS005G000082F00LogK := by
  have hBridge1 : q11EdgeS005G000082F00LogArgument = N3.frac (1162086341968966332455891337279978095248521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (63886154543925882749899059510010266693881 : Int) * 1162086341968966332455891337279978095248521 + (-351476171317177285935268190569629202274549 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082F00LogArgument.num = (1162086341968966332455891337279978095248521 : Int) ∧ q11EdgeS005G000082F00LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (63886154543925882749899059510010266693881) (-351476171317177285935268190569629202274549) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1162086341968966332455891337279978095248521 := by decide +kernel
  have hInt6 : (1162086341968966332455891337279978095248521 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1162086341968966332455891337279978095248521 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1162086341968966332455891337279978095248521 : Int) * 1 * (844907663107761645218968947050952100000000 : Int) = (1162086341968966332455891337279978095248521 : Int) * 211226915776940411304742236762738025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F00LogArgument / pow2z (2 : Int)) = N3.frac (1162086341968966332455891337279978095248521) (844907663107761645218968947050952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (844907663107761645218968947050952100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 844907663107761645218968947050952100000000 < (1162086341968966332455891337279978095248521 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G000082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1162086341968966332455891337279978095248521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G000082F00LogArgument (2) he hBridge42
theorem q11EdgeS005G000082F00LogDown_exact : rdn (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK) = q11EdgeS005G000082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogArgument = N3.frac (1162086341968966332455891337279978095248521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1689815326215523290437937894101904200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1162086341968966332455891337279978095248521 : Int) * 1 * (1689815326215523290437937894101904200000000 : Int) = (1162086341968966332455891337279978095248521 : Int) * 211226915776940411304742236762738025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK) = N3.frac (1162086341968966332455891337279978095248521) (1689815326215523290437937894101904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1689815326215523290437937894101904200000000 : Nat) := by decide +kernel
  have hInt17 : (756134369035 : Int) * 1689815326215523290437937894101904200000000 ≤ (1162086341968966332455891337279978095248521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1162086341968966332455891337279978095248521 : Int) * 1099511627776 < ((756134369035 : Int)+1) * 1689815326215523290437937894101904200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK)) = N3.frac (756134369035) 1099511627776 := root129_rdn_cert (756134369035 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F00LogDown = N3.frac (756134369035) (1099511627776) := by simp only [q11EdgeS005G000082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (756134369035 : Int) * 1099511627776 = (756134369035 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK)) = q11EdgeS005G000082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F00LogUp_exact : rup (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK) = q11EdgeS005G000082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogArgument = N3.frac (1162086341968966332455891337279978095248521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1689815326215523290437937894101904200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1162086341968966332455891337279978095248521 : Int) * 1 * (1689815326215523290437937894101904200000000 : Int) = (1162086341968966332455891337279978095248521 : Int) * 211226915776940411304742236762738025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK) = N3.frac (1162086341968966332455891337279978095248521) (1689815326215523290437937894101904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1689815326215523290437937894101904200000000 : Nat) := by decide +kernel
  have hInt17 : ((756134369036 : Int)-1) * 1689815326215523290437937894101904200000000 < (1162086341968966332455891337279978095248521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1162086341968966332455891337279978095248521 : Int) * 1099511627776 ≤ (756134369036 : Int) * 1689815326215523290437937894101904200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK)) = N3.frac (756134369036) 1099511627776 := root129_rup_cert (756134369036 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F00LogUp = N3.frac (189033592259) (274877906944) := by simp only [q11EdgeS005G000082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (756134369036 : Int) * 274877906944 = (189033592259 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082F00LogArgument / pow2z q11EdgeS005G000082F00LogK)) = q11EdgeS005G000082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F00LogY_exact : logCoordinate q11EdgeS005G000082F00LogDown = q11EdgeS005G000082F00LogY := by
  have hBridge1 : q11EdgeS005G000082F00LogDown = N3.frac (756134369035) (1099511627776) := by simp only [q11EdgeS005G000082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((756134369035 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-343377258741 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082F00LogDown - (1 : Rat)) = N3.frac (-343377258741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((756134369035 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1855645996811 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F00LogDown + (1 : Rat)) = N3.frac (1855645996811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-343377258741 : Int) * 1099511627776 * (1855645996811 : Int) = (-343377258741 : Int) * 1099511627776 * (1855645996811 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082F00LogDown - (1 : Rat)) / (q11EdgeS005G000082F00LogDown + (1 : Rat))) = N3.frac (-343377258741) (1855645996811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082F00LogDown = ((q11EdgeS005G000082F00LogDown - (1 : Rat)) / (q11EdgeS005G000082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082F00LogDown = N3.frac (-343377258741) (1855645996811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-343377258741 : Int) * 1855645996811 = (-343377258741 : Int) * 1855645996811 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082F00LogDown = q11EdgeS005G000082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082F00LogH0 : Rat := ((17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532 : Rat) / 16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035)
def q11EdgeS005G000082F00LogH1 : Rat := ((5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611 : Rat) / 14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505)
def q11EdgeS005G000082F00LogH2 : Rat := ((292985982965820916607703580799544278404540491053942941320936464260419008032 : Rat) / 1429021683424401909286797693113356563879608899720626506288862788764911732635)
def q11EdgeS005G000082F00LogH3 : Rat := ((12181785501564741813144975044799143811486026917621 : Rat) / 83000088647275100737739447464077015990116904524887)
def q11EdgeS005G000082F00LogH4 : Rat := ((3539892199697449181092060 : Rat) / 30990798589326208399527489)
def q11EdgeS005G000082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F00LogP1 : Rat := ((117907941820483660905081 : Rat) / 3443422065480689822169721)
def q11EdgeS005G000082F00LogP2 : Rat := ((13902282744342559836114032108645943772091616561 : Rat) / 11857155521039300105391349637725287998588129217841)
def q11EdgeS005G000082F00LogP3 : Rat := ((1639189544991856469961222723774481169058361657274325747474345668646441 : Rat) / 40829190954982911693908505517524473253703111420589328751110365393283192361)
def q11EdgeS005G000082F00LogP4 : Rat := ((193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721 : Rat) / 140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281)
def q11EdgeS005G000082F00LogP5 : Rat := ((22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401 : Rat) / 484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601)
def q11EdgeS005G000082F00LogP6 : Rat := ((2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481 : Rat) / 1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321)
theorem q11EdgeS005G000082F00LogH6_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 6 0 = q11EdgeS005G000082F00LogH6 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082F00LogH5_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 5 1 = q11EdgeS005G000082F00LogH5 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117907941820483660905081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3443422065480689822169721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH6)) = q11EdgeS005G000082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 5 0 q11EdgeS005G000082F00LogH6 q11EdgeS005G000082F00LogH5 q11EdgeS005G000082F00LogH6_exact hBridge32
theorem q11EdgeS005G000082F00LogH4_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 4 2 = q11EdgeS005G000082F00LogH4 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH4 = N3.frac (3539892199697449181092060) (30990798589326208399527489) := by simp only [q11EdgeS005G000082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117907941820483660905081 : Int) * (1 : Int) * (3443422065480689822169721 : Int) = (10718903801862150991371 : Int) * 3443422065480689822169721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH5) = N3.frac (10718903801862150991371) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30990798589326208399527489 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3443422065480689822169721 + (10718903801862150991371 : Int) * 9) * (30990798589326208399527489 : Int) = (3539892199697449181092060 : Int) * 9 * 3443422065480689822169721 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH5)) = N3.frac (3539892199697449181092060) (30990798589326208399527489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30990798589326208399527489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30990798589326208399527489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3539892199697449181092060 : Int) * 30990798589326208399527489 = (3539892199697449181092060 : Int) * 30990798589326208399527489 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH5)) = q11EdgeS005G000082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 4 1 q11EdgeS005G000082F00LogH5 q11EdgeS005G000082F00LogH4 q11EdgeS005G000082F00LogH5_exact hBridge32
theorem q11EdgeS005G000082F00LogH3_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 3 3 = q11EdgeS005G000082F00LogH3 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH3 = N3.frac (12181785501564741813144975044799143811486026917621) (83000088647275100737739447464077015990116904524887) := by simp only [q11EdgeS005G000082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F00LogH4 = N3.frac (3539892199697449181092060) (30990798589326208399527489) := by simp only [q11EdgeS005G000082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30990798589326208399527489 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11857155521039300105391349637725287998588129217841 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117907941820483660905081 : Int) * (3539892199697449181092060 : Int) * (11857155521039300105391349637725287998588129217841 : Int) = (46375711503634529679089343867693687556842528540 : Int) * 3443422065480689822169721 * 30990798589326208399527489 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH4) = N3.frac (46375711503634529679089343867693687556842528540) (11857155521039300105391349637725287998588129217841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11857155521039300105391349637725287998588129217841 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (83000088647275100737739447464077015990116904524887 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11857155521039300105391349637725287998588129217841 + (46375711503634529679089343867693687556842528540 : Int) * 7) * (83000088647275100737739447464077015990116904524887 : Int) = (12181785501564741813144975044799143811486026917621 : Int) * 7 * 11857155521039300105391349637725287998588129217841 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH4)) = N3.frac (12181785501564741813144975044799143811486026917621) (83000088647275100737739447464077015990116904524887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83000088647275100737739447464077015990116904524887 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83000088647275100737739447464077015990116904524887 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12181785501564741813144975044799143811486026917621 : Int) * 83000088647275100737739447464077015990116904524887 = (12181785501564741813144975044799143811486026917621 : Int) * 83000088647275100737739447464077015990116904524887 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH4)) = q11EdgeS005G000082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 3 2 q11EdgeS005G000082F00LogH4 q11EdgeS005G000082F00LogH3 q11EdgeS005G000082F00LogH4_exact hBridge32
theorem q11EdgeS005G000082F00LogH2_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 2 4 = q11EdgeS005G000082F00LogH2 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH2 = N3.frac (292985982965820916607703580799544278404540491053942941320936464260419008032) (1429021683424401909286797693113356563879608899720626506288862788764911732635) := by simp only [q11EdgeS005G000082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F00LogH3 = N3.frac (12181785501564741813144975044799143811486026917621) (83000088647275100737739447464077015990116904524887) := by simp only [q11EdgeS005G000082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83000088647275100737739447464077015990116904524887 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (285804336684880381857359538622671312775921779944125301257772557752982346527 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117907941820483660905081 : Int) * (12181785501564741813144975044799143811486026917621 : Int) * (285804336684880381857359538622671312775921779944125301257772557752982346527 : Int) = (1436329256188106950068808435374593125723742221963528012632781301487332301 : Int) * 3443422065480689822169721 * 83000088647275100737739447464077015990116904524887 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH3) = N3.frac (1436329256188106950068808435374593125723742221963528012632781301487332301) (285804336684880381857359538622671312775921779944125301257772557752982346527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (285804336684880381857359538622671312775921779944125301257772557752982346527 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1429021683424401909286797693113356563879608899720626506288862788764911732635 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 285804336684880381857359538622671312775921779944125301257772557752982346527 + (1436329256188106950068808435374593125723742221963528012632781301487332301 : Int) * 5) * (1429021683424401909286797693113356563879608899720626506288862788764911732635 : Int) = (292985982965820916607703580799544278404540491053942941320936464260419008032 : Int) * 5 * 285804336684880381857359538622671312775921779944125301257772557752982346527 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH3)) = N3.frac (292985982965820916607703580799544278404540491053942941320936464260419008032) (1429021683424401909286797693113356563879608899720626506288862788764911732635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1429021683424401909286797693113356563879608899720626506288862788764911732635 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1429021683424401909286797693113356563879608899720626506288862788764911732635 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (292985982965820916607703580799544278404540491053942941320936464260419008032 : Int) * 1429021683424401909286797693113356563879608899720626506288862788764911732635 = (292985982965820916607703580799544278404540491053942941320936464260419008032 : Int) * 1429021683424401909286797693113356563879608899720626506288862788764911732635 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH3)) = q11EdgeS005G000082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 2 3 q11EdgeS005G000082F00LogH3 q11EdgeS005G000082F00LogH2 q11EdgeS005G000082F00LogH3_exact hBridge32
theorem q11EdgeS005G000082F00LogH1_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 1 5 = q11EdgeS005G000082F00LogH1 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH1 = N3.frac (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611) (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505) := by simp only [q11EdgeS005G000082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F00LogH2 = N3.frac (292985982965820916607703580799544278404540491053942941320936464260419008032) (1429021683424401909286797693113356563879608899720626506288862788764911732635) := by simp only [q11EdgeS005G000082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1429021683424401909286797693113356563879608899720626506288862788764911732635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4920724796753946472748238683021634384774361872655090468193466297696490943720420693252999325144544835 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117907941820483660905081 : Int) * (292985982965820916607703580799544278404540491053942941320936464260419008032 : Int) * (4920724796753946472748238683021634384774361872655090468193466297696490943720420693252999325144544835 : Int) = (34545374233751229549617480961932978798742914842348009903431712802527009131857858964949053328610592 : Int) * 3443422065480689822169721 * 1429021683424401909286797693113356563879608899720626506288862788764911732635 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH2) = N3.frac (34545374233751229549617480961932978798742914842348009903431712802527009131857858964949053328610592) (4920724796753946472748238683021634384774361872655090468193466297696490943720420693252999325144544835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4920724796753946472748238683021634384774361872655090468193466297696490943720420693252999325144544835 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4920724796753946472748238683021634384774361872655090468193466297696490943720420693252999325144544835 + (34545374233751229549617480961932978798742914842348009903431712802527009131857858964949053328610592 : Int) * 3) * (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 : Int) = (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611 : Int) * 3 * 4920724796753946472748238683021634384774361872655090468193466297696490943720420693252999325144544835 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH2)) = N3.frac (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611) (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611 : Int) * 14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 = (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611 : Int) * 14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH2)) = q11EdgeS005G000082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 1 4 q11EdgeS005G000082F00LogH2 q11EdgeS005G000082F00LogH1 q11EdgeS005G000082F00LogH2_exact hBridge32
theorem q11EdgeS005G000082F00LogH0_exact : hsum (q11EdgeS005G000082F00LogY ^ 2) 0 6 = q11EdgeS005G000082F00LogH0 := by
  have hBridge1 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge8 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F00LogH0 = N3.frac (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532) (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035) := by simp only [q11EdgeS005G000082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F00LogH1 = N3.frac (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611) (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505) := by simp only [q11EdgeS005G000082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117907941820483660905081 : Int) * (5024360919455200161397091125907433321170590617182134497903761436104071971115994270147846485130376611 : Int) * (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) = (197470684992078511225406712614075092369836131771097344112852417642799390729619257558701723881792952671719324859987551153497 : Int) * 3443422065480689822169721 * 14762174390261839418244716049064903154323085617965271404580398893089472831161262079758997975433634505 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH1) = N3.frac (197470684992078511225406712614075092369836131771097344112852417642799390729619257558701723881792952671719324859987551153497) (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 + (197470684992078511225406712614075092369836131771097344112852417642799390729619257558701723881792952671719324859987551153497 : Int) * 1) * (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) = (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532 : Int) * 1 * 16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH1)) = N3.frac (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532) (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532 : Int) * 16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 = (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532 : Int) * 16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F00LogY ^ 2) * q11EdgeS005G000082F00LogH1)) = q11EdgeS005G000082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 0 5 q11EdgeS005G000082F00LogH1 q11EdgeS005G000082F00LogH0 q11EdgeS005G000082F00LogH1_exact hBridge32
theorem q11EdgeS005G000082F00LogP0_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F00LogP0 := by
  have hBridge1 : q11EdgeS005G000082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082F00LogP1_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F00LogP1 := by
  have hBridge1 : q11EdgeS005G000082F00LogP1 = N3.frac (117907941820483660905081) (3443422065480689822169721) := by simp only [q11EdgeS005G000082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge10 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117907941820483660905081 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1 * 3443422065480689822169721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogP0 * (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117907941820483660905081 : Int) * 3443422065480689822169721 = (117907941820483660905081 : Int) * 3443422065480689822169721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F00LogP0 * (q11EdgeS005G000082F00LogY ^ 2)) = q11EdgeS005G000082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 0 q11EdgeS005G000082F00LogP0 q11EdgeS005G000082F00LogP1 q11EdgeS005G000082F00LogP0_exact hBridge19
theorem q11EdgeS005G000082F00LogP2_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F00LogP2 := by
  have hBridge1 : q11EdgeS005G000082F00LogP2 = N3.frac (13902282744342559836114032108645943772091616561) (11857155521039300105391349637725287998588129217841) := by simp only [q11EdgeS005G000082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F00LogP1 = N3.frac (117907941820483660905081) (3443422065480689822169721) := by simp only [q11EdgeS005G000082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge10 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge9.trans hBridge8
  have hInt11 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11857155521039300105391349637725287998588129217841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117907941820483660905081 : Int) * (117907941820483660905081 : Int) * (11857155521039300105391349637725287998588129217841 : Int) = (13902282744342559836114032108645943772091616561 : Int) * 3443422065480689822169721 * 3443422065480689822169721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogP1 * (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (13902282744342559836114032108645943772091616561) (11857155521039300105391349637725287998588129217841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11857155521039300105391349637725287998588129217841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11857155521039300105391349637725287998588129217841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13902282744342559836114032108645943772091616561 : Int) * 11857155521039300105391349637725287998588129217841 = (13902282744342559836114032108645943772091616561 : Int) * 11857155521039300105391349637725287998588129217841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F00LogP1 * (q11EdgeS005G000082F00LogY ^ 2)) = q11EdgeS005G000082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 1 q11EdgeS005G000082F00LogP1 q11EdgeS005G000082F00LogP2 q11EdgeS005G000082F00LogP1_exact hBridge19
theorem q11EdgeS005G000082F00LogP3_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F00LogP3 := by
  have hBridge1 : q11EdgeS005G000082F00LogP3 = N3.frac (1639189544991856469961222723774481169058361657274325747474345668646441) (40829190954982911693908505517524473253703111420589328751110365393283192361) := by simp only [q11EdgeS005G000082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F00LogP2 = N3.frac (13902282744342559836114032108645943772091616561) (11857155521039300105391349637725287998588129217841) := by simp only [q11EdgeS005G000082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge10 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge9.trans hBridge8
  have hInt11 : (11857155521039300105391349637725287998588129217841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40829190954982911693908505517524473253703111420589328751110365393283192361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13902282744342559836114032108645943772091616561 : Int) * (117907941820483660905081 : Int) * (40829190954982911693908505517524473253703111420589328751110365393283192361 : Int) = (1639189544991856469961222723774481169058361657274325747474345668646441 : Int) * 11857155521039300105391349637725287998588129217841 * 3443422065480689822169721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogP2 * (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (1639189544991856469961222723774481169058361657274325747474345668646441) (40829190954982911693908505517524473253703111420589328751110365393283192361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40829190954982911693908505517524473253703111420589328751110365393283192361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40829190954982911693908505517524473253703111420589328751110365393283192361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1639189544991856469961222723774481169058361657274325747474345668646441 : Int) * 40829190954982911693908505517524473253703111420589328751110365393283192361 = (1639189544991856469961222723774481169058361657274325747474345668646441 : Int) * 40829190954982911693908505517524473253703111420589328751110365393283192361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F00LogP2 * (q11EdgeS005G000082F00LogY ^ 2)) = q11EdgeS005G000082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 2 q11EdgeS005G000082F00LogP2 q11EdgeS005G000082F00LogP3 q11EdgeS005G000082F00LogP2_exact hBridge19
theorem q11EdgeS005G000082F00LogP4_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F00LogP4 := by
  have hBridge1 : q11EdgeS005G000082F00LogP4 = N3.frac (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721) (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281) := by simp only [q11EdgeS005G000082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F00LogP3 = N3.frac (1639189544991856469961222723774481169058361657274325747474345668646441) (40829190954982911693908505517524473253703111420589328751110365393283192361) := by simp only [q11EdgeS005G000082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge10 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge9.trans hBridge8
  have hInt11 : (40829190954982911693908505517524473253703111420589328751110365393283192361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1639189544991856469961222723774481169058361657274325747474345668646441 : Int) * (117907941820483660905081 : Int) * (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 : Int) = (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721 : Int) * 40829190954982911693908505517524473253703111420589328751110365393283192361 * 3443422065480689822169721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogP3 * (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721) (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721 : Int) * 140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 = (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721 : Int) * 140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F00LogP3 * (q11EdgeS005G000082F00LogY ^ 2)) = q11EdgeS005G000082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 3 q11EdgeS005G000082F00LogP3 q11EdgeS005G000082F00LogP4 q11EdgeS005G000082F00LogP3_exact hBridge19
theorem q11EdgeS005G000082F00LogP5_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F00LogP5 := by
  have hBridge1 : q11EdgeS005G000082F00LogP5 = N3.frac (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401) (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601) := by simp only [q11EdgeS005G000082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F00LogP4 = N3.frac (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721) (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281) := by simp only [q11EdgeS005G000082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge10 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge9.trans hBridge8
  have hInt11 : (140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (193273465503644896932908500441899347153573080089177938184601488559861027453988409778249466721 : Int) * (117907941820483660905081 : Int) * (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 : Int) = (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401 : Int) * 140592137050112756364235390943475268136410339218716870519813322791328312677726305521514266432701281 * 3443422065480689822169721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogP4 * (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401) (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401 : Int) * 484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 = (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401 : Int) * 484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F00LogP4 * (q11EdgeS005G000082F00LogY ^ 2)) = q11EdgeS005G000082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 4 q11EdgeS005G000082F00LogP4 q11EdgeS005G000082F00LogP5 q11EdgeS005G000082F00LogP4_exact hBridge19
theorem q11EdgeS005G000082F00LogP6_exact : (q11EdgeS005G000082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F00LogP6 := by
  have hBridge1 : q11EdgeS005G000082F00LogP6 = N3.frac (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481) (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321) := by simp only [q11EdgeS005G000082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F00LogP5 = N3.frac (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401) (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601) := by simp only [q11EdgeS005G000082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge10 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge9.trans hBridge8
  have hInt11 : (484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22788476526047018324758906235841910000736964858971992924116557434777111438344450398874131846942326219802084449309401 : Int) * (117907941820483660905081 : Int) * (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 : Int) = (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481 : Int) * 484118066951443485359657066057599770444320725448075456597057546121733262120987381185797190968483124750577941556286476112601 * 3443422065480689822169721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F00LogP5 * (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481) (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481 : Int) * 1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 = (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481 : Int) * 1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F00LogP5 * (q11EdgeS005G000082F00LogY ^ 2)) = q11EdgeS005G000082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00LogY ^ 2) 5 q11EdgeS005G000082F00LogP5 q11EdgeS005G000082F00LogP6 q11EdgeS005G000082F00LogP5_exact hBridge19
def q11EdgeS005G000082F00LogPositive : QI := ⟨((1874710484337 : Rat) / 1099511627776), ((937355242849 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082F00LogPositive_exact : logPos q11EdgeS005G000082F00LogArgument q11EdgeS005G000082F00LogK = q11EdgeS005G000082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082F00LogArgument q11EdgeS005G000082F00LogK q11EdgeS005G000082F00LogDown q11EdgeS005G000082F00LogUp q11EdgeS005G000082F00LogY q11EdgeS005G000082F00LogH0 q11EdgeS005G000082F00LogP6 q11EdgeS005G000082F00LogPositive
    q11EdgeS005G000082F00LogDown_exact q11EdgeS005G000082F00LogUp_exact q11EdgeS005G000082F00LogY_exact q11EdgeS005G000082F00LogH0_exact q11EdgeS005G000082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F00LogDown = N3.frac (756134369035) (1099511627776) := by simp only [q11EdgeS005G000082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F00LogUp = N3.frac (189033592259) (274877906944) := by simp only [q11EdgeS005G000082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F00LogY = N3.frac (-343377258741) (1855645996811) := by simp only [q11EdgeS005G000082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082F00LogH0 = N3.frac (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532) (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035) := by simp only [q11EdgeS005G000082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F00LogP6 = N3.frac (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481) (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321) := by simp only [q11EdgeS005G000082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (756134369035 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1855645996811 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-343377258741 : Int) * 1 < (0 : Int) * 1855645996811 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082F00LogY) = N3.frac (343377258741) (1855645996811) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-343377258741) (1855645996811))
  have hInt18 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-343377258741 : Int) * (17141603028292600498813404024630067057921061522453738325009866531903463564964177599061603407778702318941947279330014215094532 : Int) * (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) = (-5886036658281537424936795897244369272955940975948976686029620891503291939780770673829252352151154798240545736292883292263723142338304212 : Int) * 1855645996811 * 16944132343300521987587997312015991965551225390682640980897014114260664174234558341502901683896909366270227954470026663941035 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0) = N3.frac (-5886036658281537424936795897244369272955940975948976686029620891503291939780770673829252352151154798240545736292883292263723142338304212) (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5886036658281537424936795897244369272955940975948976686029620891503291939780770673829252352151154798240545736292883292263723142338304212 : Int) * (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) = (-11772073316563074849873591794488738545911881951897953372059241783006583879561541347658504704302309596481091472585766584527446284676608424 : Int) * 1 * 31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) = N3.frac (-11772073316563074849873591794488738545911881951897953372059241783006583879561541347658504704302309596481091472585766584527446284676608424) (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3093404248575993374336285860139197370650031919278993188243619822852020035361902848743969137385854141713412246856097548144880860041835034972876052091146968470331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (343377258741 : Int) * (2686942364410609446402152005536597408065713122748042432506890014539296642061216192094099405920437918892374956825776625796493200353061966481 : Int) * (3093404248575993374336285860139197370650031919278993188243619822852020035361902848743969137385854141713412246856097548144880860041835034972876052091146968470331 : Int) = (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * 1855645996811 * 1667022834038458408599986056157560711329905072255193320097384587708312622969958603847483369702776611323262551351918320846836295943512923659328754321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) = N3.frac (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421) (3093404248575993374336285860139197370650031919278993188243619822852020035361902848743969137385854141713412246856097548144880860041835034972876052091146968470331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1855645996811 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-343377258741 : Int) * (-343377258741 : Int) * (3443422065480689822169721 : Int) = (117907941820483660905081 : Int) * 1855645996811 * 1855645996811 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) = N3.frac (117907941820483660905081) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082F00LogY ^ 2) = (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogY) := pow_two q11EdgeS005G000082F00LogY
  have hBridge39 : (q11EdgeS005G000082F00LogY ^ 2) = N3.frac (117907941820483660905081) (3443422065480689822169721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3443422065480689822169721 - (117907941820483660905081 : Int) * 1) * (3443422065480689822169721 : Int) = (3325514123660206161264640 : Int) * 1 * 3443422065480689822169721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2)) = N3.frac (3325514123660206161264640) (3443422065480689822169721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3093404248575993374336285860139197370650031919278993188243619822852020035361902848743969137385854141713412246856097548144880860041835034972876052091146968470331 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3443422065480689822169721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2987481442358098273392859067033674868789159389698085108216050078723777228123220616537358564515908241903808470446154833850363023636833342463602130930367505367040 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3325514123660206161264640 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * 3443422065480689822169721 * (2987481442358098273392859067033674868789159389698085108216050078723777228123220616537358564515908241903808470446154833850363023636833342463602130930367505367040 : Int) = (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * 3093404248575993374336285860139197370650031919278993188243619822852020035361902848743969137385854141713412246856097548144880860041835034972876052091146968470331 * (3325514123660206161264640 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))) = N3.frac (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421) (2987481442358098273392859067033674868789159389698085108216050078723777228123220616537358564515908241903808470446154833850363023636833342463602130930367505367040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2987481442358098273392859067033674868789159389698085108216050078723777228123220616537358564515908241903808470446154833850363023636833342463602130930367505367040 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * (1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 : Int) = (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * 1 * 2987481442358098273392859067033674868789159389698085108216050078723777228123220616537358564515908241903808470446154833850363023636833342463602130930367505367040 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2)))) = N3.frac (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421) (1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G000082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G000082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((189033592259 : Int) * 1099511627776 - (756134369035 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082F00LogUp - q11EdgeS005G000082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (756134369035 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (756134369035 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (756134369035 : Int) = (1 : Int) * 1099511627776 * (756134369035 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F00LogUp - q11EdgeS005G000082F00LogDown) / q11EdgeS005G000082F00LogDown) = N3.frac (1) (756134369035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-11772073316563074849873591794488738545911881951897953372059241783006583879561541347658504704302309596481091472585766584527446284676608424 : Int) * 1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 - (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * 31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385) * (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 : Int) = (-3914819614357839381206107160978629755318016480155727965975369319220618528111561837371595302625522657951667737909906036518267596274145104218780811000280035555683 : Int) * 31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 * 1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) = N3.frac (-3914819614357839381206107160978629755318016480155727965975369319220618528111561837371595302625522657951667737909906036518267596274145104218780811000280035555683) (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3914819614357839381206107160978629755318016480155727965975369319220618528111561837371595302625522657951667737909906036518267596274145104218780811000280035555683 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640) * (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 : Int) = (1700230211493658428490126962926618275590939769269964458370425141871899066704885972192159296520894123406464566788251099217099998164539737696819724268152218881668768703978635789 : Int) * 10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogK : Rat) * L2.lo)) = N3.frac (1700230211493658428490126962926618275590939769269964458370425141871899066704885972192159296520894123406464566788251099217099998164539737696819724268152218881668768703978635789) (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-11772073316563074849873591794488738545911881951897953372059241783006583879561541347658504704302309596481091472585766584527446284676608424 : Int) * 1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 + (922634903486376149842730520744352272734130335280533659298165401787689314973206695953834330326116598535534607681953404494392380868080511415952606260421 : Int) * 31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385) * (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 : Int) = (-3914819601440950732396841063180402464897084661877903272047898089046302903083911427746701559271842033386035358412421528970919933352651772065653651176943547909789 : Int) * 31442311352281402381394352241635103998888270813175822234750678564990766421884403196542486947063810807934639453764730152030610802302039385 * 1493740721179049136696429533516837434394579694849042554108025039361888614061610308268679282257954120951904235223077416925181511818416671231801065465183752683520 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) = N3.frac (-3914819601440950732396841063180402464897084661877903272047898089046302903083911427746701559271842033386035358412421528970919933352651772065653651176943547909789) (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (756134369035 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2091237009650668791375001346923572408152411572788659575751235055106644059686254431576150995161135769332665929312308383695254116545783339724521491651257253756928 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3914819601440950732396841063180402464897084661877903272047898089046302903083911427746701559271842033386035358412421528970919933352651772065653651176943547909789 : Int) * 756134369035 + (1 : Int) * 10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640) * (2091237009650668791375001346923572408152411572788659575751235055106644059686254431576150995161135769332665929312308383695254116545783339724521491651257253756928 : Int) = (-782963920285424451524489274355794177218635066161369399246687709049787146010181201597745437989733468478942322613270392424390024275266629226329238663212244625337 : Int) * 10456185048253343956875006734617862040762057863943297878756175275533220298431272157880754975805678846663329646561541918476270582728916698622607458256286268784640 * 756134369035 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogUp - q11EdgeS005G000082F00LogDown) / q11EdgeS005G000082F00LogDown)) = N3.frac (-782963920285424451524489274355794177218635066161369399246687709049787146010181201597745437989733468478942322613270392424390024275266629226329238663212244625337) (2091237009650668791375001346923572408152411572788659575751235055106644059686254431576150995161135769332665929312308383695254116545783339724521491651257253756928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2091237009650668791375001346923572408152411572788659575751235055106644059686254431576150995161135769332665929312308383695254116545783339724521491651257253756928 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-782963920285424451524489274355794177218635066161369399246687709049787146010181201597745437989733468478942322613270392424390024275266629226329238663212244625337 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2091237009650668791375001346923572408152411572788659575751235055106644059686254431576150995161135769332665929312308383695254116545783339724521491651257253756928) * (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 : Int) = (1700230212726827709840742401802238059096900822121902186857842071838206963480791996668159870019824971721760586320547385889340013560419157390057356011812722509909909296054828531 : Int) * 2091237009650668791375001346923572408152411572788659575751235055106644059686254431576150995161135769332665929312308383695254116545783339724521491651257253756928 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogUp - q11EdgeS005G000082F00LogDown) / q11EdgeS005G000082F00LogDown)) + ((q11EdgeS005G000082F00LogK : Rat) * L2.hi)) = N3.frac (1700230212726827709840742401802238059096900822121902186857842071838206963480791996668159870019824971721760586320547385889340013560419157390057356011812722509909909296054828531) (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1874710484337 : Int) * 997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 ≤ (1700230211493658428490126962926618275590939769269964458370425141871899066704885972192159296520894123406464566788251099217099998164539737696819724268152218881668768703978635789 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1700230211493658428490126962926618275590939769269964458370425141871899066704885972192159296520894123406464566788251099217099998164539737696819724268152218881668768703978635789 : Int) * 1099511627776 < ((1874710484337 : Int)+1) * 997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogK : Rat) * L2.lo))) = N3.frac (1874710484337) 1099511627776 := root129_rdn_cert (1874710484337 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1874710485698 : Int)-1) * 997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 < (1700230212726827709840742401802238059096900822121902186857842071838206963480791996668159870019824971721760586320547385889340013560419157390057356011812722509909909296054828531 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1700230212726827709840742401802238059096900822121902186857842071838206963480791996668159870019824971721760586320547385889340013560419157390057356011812722509909909296054828531 : Int) * 1099511627776 ≤ (1874710485698 : Int) * 997179512811025996863842652761255458904462610620813167453401114991495160906913009441447732525413403192837681442407790992381151459590597021351571870449664000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogUp - q11EdgeS005G000082F00LogDown) / q11EdgeS005G000082F00LogDown)) + ((q11EdgeS005G000082F00LogK : Rat) * L2.hi))) = N3.frac (1874710485698) 1099511627776 := root129_rup_cert (1874710485698 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082F00LogPositive.lo = N3.frac (1874710484337) (1099511627776) := by simp only [q11EdgeS005G000082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082F00LogPositive.hi = N3.frac (937355242849) (549755813888) := by simp only [q11EdgeS005G000082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1874710484337 : Int) * 1099511627776 = (1874710484337 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogK : Rat) * L2.lo))) = q11EdgeS005G000082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1874710485698 : Int) * 549755813888 = (937355242849 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082F00LogY * q11EdgeS005G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082F00LogY) * q11EdgeS005G000082F00LogP6) / ((1 : Rat) - (q11EdgeS005G000082F00LogY ^ 2))))) + ((q11EdgeS005G000082F00LogUp - q11EdgeS005G000082F00LogDown) / q11EdgeS005G000082F00LogDown)) + ((q11EdgeS005G000082F00LogK : Rat) * L2.hi))) = q11EdgeS005G000082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082F00LogValue : QI := ⟨((1874710484337 : Rat) / 1099511627776), ((937355242849 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082F00LogValue_exact : logI q11EdgeS005G000082F00LogArgument = q11EdgeS005G000082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082F00LogArgument q11EdgeS005G000082F00LogK q11EdgeS005G000082F00LogPositive q11EdgeS005G000082F00LogValue q11EdgeS005G000082F00LogK_exact q11EdgeS005G000082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F00LogArgument = N3.frac (1162086341968966332455891337279978095248521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (1162086341968966332455891337279978095248521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F00LogPositive.lo = N3.frac (1874710484337) (1099511627776) := by simp only [q11EdgeS005G000082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082F00LogPositive.hi = N3.frac (937355242849) (549755813888) := by simp only [q11EdgeS005G000082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082F00LogValue.lo = N3.frac (1874710484337) (1099511627776) := by simp only [q11EdgeS005G000082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082F00LogValue.hi = N3.frac (937355242849) (549755813888) := by simp only [q11EdgeS005G000082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1874710484337 : Int) * 1099511627776 = (1874710484337 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F00LogPositive.lo = q11EdgeS005G000082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (937355242849 : Int) * 549755813888 = (937355242849 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082F00LogPositive.hi = q11EdgeS005G000082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082F00AtanMagnitude : Rat := ((319901194769142679487 : Rat) / 163657967262500000000)
def q11EdgeS005G000082F00AtanReduced : Rat := ((163657967262500000000 : Rat) / 319901194769142679487)
def q11EdgeS005G000082F00AtanRatio : Rat := ((7414739755857320513 : Rat) / 803460356800785358974)
def q11EdgeS005G000082F00AtanDown : Rat := ((5073425533 : Rat) / 549755813888)
def q11EdgeS005G000082F00AtanUp : Rat := ((10146851067 : Rat) / 1099511627776)
def q11EdgeS005G000082F00AtanIndex : Nat := 2
theorem q11EdgeS005G000082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082F00AtanArgument = q11EdgeS005G000082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082F00AtanArgument = N3.frac (319901194769142679487) (163657967262500000000) := by simp only [q11EdgeS005G000082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 163657967262500000000 ≤ (319901194769142679487 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082F00AtanMagnitude = N3.frac (319901194769142679487) (163657967262500000000) := by simp only [q11EdgeS005G000082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (319901194769142679487 : Int) * 163657967262500000000 = (319901194769142679487 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F00AtanArgument = q11EdgeS005G000082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082F00AtanMagnitude = q11EdgeS005G000082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G000082F00AtanMagnitude = N3.frac (319901194769142679487) (163657967262500000000) := by simp only [q11EdgeS005G000082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 163657967262500000000 < (319901194769142679487 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 163657967262500000000 * (319901194769142679487 : Int) = (163657967262500000000 : Int) * 1 * (319901194769142679487 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082F00AtanMagnitude) = N3.frac (163657967262500000000) (319901194769142679487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082F00AtanReduced = N3.frac (163657967262500000000) (319901194769142679487) := by simp only [q11EdgeS005G000082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (163657967262500000000 : Int) * 319901194769142679487 = (163657967262500000000 : Int) * 319901194769142679487 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082F00AtanMagnitude) = q11EdgeS005G000082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082F00AtanIndex_exact : atIdx q11EdgeS005G000082F00AtanReduced = q11EdgeS005G000082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G000082F00AtanReduced = N3.frac (163657967262500000000) (319901194769142679487) := by simp only [q11EdgeS005G000082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (319901194769142679487 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 319901194769142679487 ≤ (163657967262500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (319901194769142679487 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 319901194769142679487 ≤ (163657967262500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (319901194769142679487 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (163657967262500000000 : Int) * 8 < (5 : Int) * 319901194769142679487 := by decide +kernel
  have hBridge37 : q11EdgeS005G000082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G000082F00AtanIndex]
theorem q11EdgeS005G000082F00AtanRatio_exact : (q11EdgeS005G000082F00AtanReduced - (q11EdgeS005G000082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082F00AtanReduced * ((q11EdgeS005G000082F00AtanIndex : Rat) / 4)) = q11EdgeS005G000082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G000082F00AtanReduced = N3.frac (163657967262500000000) (319901194769142679487) := by simp only [q11EdgeS005G000082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G000082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G000082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (639802389538285358974 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((163657967262500000000 : Int) * 2 - (1 : Int) * 319901194769142679487) * (639802389538285358974 : Int) = (7414739755857320513 : Int) * 319901194769142679487 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082F00AtanReduced - ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (7414739755857320513) (639802389538285358974) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (163657967262500000000 : Int) * (1 : Int) * (319901194769142679487 : Int) = (81828983631250000000 : Int) * 319901194769142679487 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F00AtanReduced * ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (81828983631250000000) (319901194769142679487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 319901194769142679487 + (81828983631250000000 : Int) * 1) * (319901194769142679487 : Int) = (401730178400392679487 : Int) * 1 * 319901194769142679487 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082F00AtanReduced * ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (401730178400392679487) (319901194769142679487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (639802389538285358974 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (319901194769142679487 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (803460356800785358974 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (401730178400392679487 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (7414739755857320513 : Int) * 319901194769142679487 * (803460356800785358974 : Int) = (7414739755857320513 : Int) * 639802389538285358974 * (401730178400392679487 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082F00AtanReduced - ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F00AtanReduced * ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7414739755857320513) (803460356800785358974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082F00AtanRatio = N3.frac (7414739755857320513) (803460356800785358974) := by simp only [q11EdgeS005G000082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (803460356800785358974 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (803460356800785358974 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (7414739755857320513 : Int) * 803460356800785358974 = (7414739755857320513 : Int) * 803460356800785358974 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082F00AtanReduced - ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F00AtanReduced * ((q11EdgeS005G000082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082F00AtanDown_exact : rdn q11EdgeS005G000082F00AtanRatio = q11EdgeS005G000082F00AtanDown := by
  have hBridge1 : q11EdgeS005G000082F00AtanRatio = N3.frac (7414739755857320513) (803460356800785358974) := by simp only [q11EdgeS005G000082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (803460356800785358974 : Nat) := by decide +kernel
  have hInt3 : (10146851066 : Int) * 803460356800785358974 ≤ (7414739755857320513 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (7414739755857320513 : Int) * 1099511627776 < ((10146851066 : Int)+1) * 803460356800785358974 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082F00AtanRatio) = N3.frac (10146851066) 1099511627776 := root129_rdn_cert (10146851066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10146851066 : Int) * 549755813888 = (5073425533 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082F00AtanRatio) = q11EdgeS005G000082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082F00AtanUp_exact : rup q11EdgeS005G000082F00AtanRatio = q11EdgeS005G000082F00AtanUp := by
  have hBridge1 : q11EdgeS005G000082F00AtanRatio = N3.frac (7414739755857320513) (803460356800785358974) := by simp only [q11EdgeS005G000082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (803460356800785358974 : Nat) := by decide +kernel
  have hInt3 : ((10146851067 : Int)-1) * 803460356800785358974 < (7414739755857320513 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (7414739755857320513 : Int) * 1099511627776 ≤ (10146851067 : Int) * 803460356800785358974 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082F00AtanRatio) = N3.frac (10146851067) 1099511627776 := root129_rup_cert (10146851067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F00AtanUp = N3.frac (10146851067) (1099511627776) := by simp only [q11EdgeS005G000082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10146851067 : Int) * 1099511627776 = (10146851067 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082F00AtanRatio) = q11EdgeS005G000082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082F00AtanH0 : Rat := ((794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G000082F00AtanH1 : Rat := ((876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G000082F00AtanH2 : Rat := ((1739134284267360560922897846731511455187733944101450711012811214364953367 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G000082F00AtanH3 : Rat := ((822040219477152849516896254607638125829275330605 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G000082F00AtanH4 : Rat := ((302210395192770923948653 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G000082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F00AtanP1 : Rat := ((25739646638896334089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G000082F00AtanP2 : Rat := ((662529409095247348485710700363103459921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G000082F00AtanP3 : Rat := ((17053272877988457729565734665976386381529249704559037546969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G000082F00AtanP4 : Rat := ((438945217916097620011181967906644457860162001039415550529145832006601253326241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G000082F00AtanP5 : Rat := ((11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G000082F00AtanP6 : Rat := ((290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G000082F00AtanH6_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 6 0 = q11EdgeS005G000082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082F00AtanH5_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 5 1 = q11EdgeS005G000082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-25739646638896334089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH6)) = q11EdgeS005G000082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F00AtanDown ^ 2) 5 0 q11EdgeS005G000082F00AtanH6 q11EdgeS005G000082F00AtanH5 q11EdgeS005G000082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8b77ff620f23ef0 : q11EdgeS005G000082F00AtanH4 = N3.frac (302210395192770923948653) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanH4_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 4 2 = q11EdgeS005G000082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH4 = N3.frac (302210395192770923948653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8b77ff620f23ef0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-25739646638896334089 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-2339967876263303099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH5) = N3.frac (-2339967876263303099) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-2339967876263303099 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302210395192770923948653 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH5)) = N3.frac (302210395192770923948653) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302210395192770923948653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302210395192770923948653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH5)) = q11EdgeS005G000082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F00AtanDown ^ 2) 4 1 q11EdgeS005G000082F00AtanH5 q11EdgeS005G000082F00AtanH4 q11EdgeS005G000082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0902bef74d0a98c5 : q11EdgeS005G000082F00AtanH3 = N3.frac (822040219477152849516896254607638125829275330605) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanH3_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 3 3 = q11EdgeS005G000082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH3 = N3.frac (822040219477152849516896254607638125829275330605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0902bef74d0a98c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F00AtanH4 = N3.frac (302210395192770923948653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8b77ff620f23ef0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-25739646638896334089 : Int) * (302210395192770923948653 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-7778788782863138953780542181581818169532117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH4) = N3.frac (-7778788782863138953780542181581818169532117) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-7778788782863138953780542181581818169532117 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822040219477152849516896254607638125829275330605 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH4)) = N3.frac (822040219477152849516896254607638125829275330605) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822040219477152849516896254607638125829275330605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822040219477152849516896254607638125829275330605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH4)) = q11EdgeS005G000082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F00AtanDown ^ 2) 3 2 q11EdgeS005G000082F00AtanH4 q11EdgeS005G000082F00AtanH3 q11EdgeS005G000082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3440877e6b93a57c : q11EdgeS005G000082F00AtanH2 = N3.frac (1739134284267360560922897846731511455187733944101450711012811214364953367) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanH2_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 2 4 = q11EdgeS005G000082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH2 = N3.frac (1739134284267360560922897846731511455187733944101450711012811214364953367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3440877e6b93a57c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F00AtanH3 = N3.frac (822040219477152849516896254607638125829275330605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0902bef74d0a98c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-25739646638896334089 : Int) * (822040219477152849516896254607638125829275330605 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-21159024772302702132126112459791765989103377097340177628978006493845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH3) = N3.frac (-21159024772302702132126112459791765989103377097340177628978006493845) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-21159024772302702132126112459791765989103377097340177628978006493845 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1739134284267360560922897846731511455187733944101450711012811214364953367 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH3)) = N3.frac (1739134284267360560922897846731511455187733944101450711012811214364953367) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1739134284267360560922897846731511455187733944101450711012811214364953367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1739134284267360560922897846731511455187733944101450711012811214364953367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH3)) = q11EdgeS005G000082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F00AtanDown ^ 2) 2 3 q11EdgeS005G000082F00AtanH3 q11EdgeS005G000082F00AtanH2 q11EdgeS005G000082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a993c148a4d73b0d : q11EdgeS005G000082F00AtanH1 = N3.frac (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanH1_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 1 5 = q11EdgeS005G000082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH1 = N3.frac (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a993c148a4d73b0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F00AtanH2 = N3.frac (1739134284267360560922897846731511455187733944101450711012811214364953367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3440877e6b93a57c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-25739646638896334089 : Int) * (1739134284267360560922897846731511455187733944101450711012811214364953367 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-44764701934631748899430313398649542756871594620908147553404166495391639645085124335737427663 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH2) = N3.frac (-44764701934631748899430313398649542756871594620908147553404166495391639645085124335737427663) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-44764701934631748899430313398649542756871594620908147553404166495391639645085124335737427663 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH2)) = N3.frac (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH2)) = q11EdgeS005G000082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F00AtanDown ^ 2) 1 4 q11EdgeS005G000082F00AtanH2 q11EdgeS005G000082F00AtanH1 q11EdgeS005G000082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9488fc2c5b4dd94 : q11EdgeS005G000082F00AtanH0 = N3.frac (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanH0_exact : hsum (-q11EdgeS005G000082F00AtanDown ^ 2) 0 6 = q11EdgeS005G000082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge8 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (-25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F00AtanH0 = N3.frac (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9488fc2c5b4dd94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F00AtanH1 = N3.frac (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a993c148a4d73b0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-25739646638896334089 : Int) * (876043668000001144233433691357706709962258655153224954526037880291836917762570765471019806042417 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-22549054454562645439245254078566757563555109317004316411672964853941589169342511783512503222397610013194032537053113 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH1) = N3.frac (-22549054454562645439245254078566757563555109317004316411672964853941589169342511783512503222397610013194032537053113) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-22549054454562645439245254078566757563555109317004316411672964853941589169342511783512503222397610013194032537053113 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH1)) = N3.frac (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F00AtanDown ^ 2)) * q11EdgeS005G000082F00AtanH1)) = q11EdgeS005G000082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F00AtanDown ^ 2) 0 5 q11EdgeS005G000082F00AtanH1 q11EdgeS005G000082F00AtanH0 q11EdgeS005G000082F00AtanH1_exact hBridge33
theorem q11EdgeS005G000082F00AtanP0_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce0a17da40807999 : q11EdgeS005G000082F00AtanP1 = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanP1_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP1 = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce0a17da40807999
  have hBridge2 : q11EdgeS005G000082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge10 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25739646638896334089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F00AtanP0 * (q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25739646638896334089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (25739646638896334089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F00AtanP0 * (q11EdgeS005G000082F00AtanDown ^ 2)) = q11EdgeS005G000082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00AtanDown ^ 2) 0 q11EdgeS005G000082F00AtanP0 q11EdgeS005G000082F00AtanP1 q11EdgeS005G000082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6833a3e2bf3a3484 : q11EdgeS005G000082F00AtanP2 = N3.frac (662529409095247348485710700363103459921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanP2_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP2 = N3.frac (662529409095247348485710700363103459921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6833a3e2bf3a3484
  have hBridge2 : q11EdgeS005G000082F00AtanP1 = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce0a17da40807999
  have hBridge3 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge10 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25739646638896334089 : Int) * (25739646638896334089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (662529409095247348485710700363103459921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F00AtanP1 * (q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (662529409095247348485710700363103459921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (662529409095247348485710700363103459921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (662529409095247348485710700363103459921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F00AtanP1 * (q11EdgeS005G000082F00AtanDown ^ 2)) = q11EdgeS005G000082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00AtanDown ^ 2) 1 q11EdgeS005G000082F00AtanP1 q11EdgeS005G000082F00AtanP2 q11EdgeS005G000082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a97a2161a8db8179 : q11EdgeS005G000082F00AtanP3 = N3.frac (17053272877988457729565734665976386381529249704559037546969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanP3_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP3 = N3.frac (17053272877988457729565734665976386381529249704559037546969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a97a2161a8db8179
  have hBridge2 : q11EdgeS005G000082F00AtanP2 = N3.frac (662529409095247348485710700363103459921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6833a3e2bf3a3484
  have hBridge3 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge10 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (662529409095247348485710700363103459921 : Int) * (25739646638896334089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17053272877988457729565734665976386381529249704559037546969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F00AtanP2 * (q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (17053272877988457729565734665976386381529249704559037546969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17053272877988457729565734665976386381529249704559037546969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17053272877988457729565734665976386381529249704559037546969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F00AtanP2 * (q11EdgeS005G000082F00AtanDown ^ 2)) = q11EdgeS005G000082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00AtanDown ^ 2) 2 q11EdgeS005G000082F00AtanP2 q11EdgeS005G000082F00AtanP3 q11EdgeS005G000082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37503d48f4b261ad : q11EdgeS005G000082F00AtanP4 = N3.frac (438945217916097620011181967906644457860162001039415550529145832006601253326241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanP4_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP4 = N3.frac (438945217916097620011181967906644457860162001039415550529145832006601253326241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_37503d48f4b261ad
  have hBridge2 : q11EdgeS005G000082F00AtanP3 = N3.frac (17053272877988457729565734665976386381529249704559037546969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a97a2161a8db8179
  have hBridge3 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge10 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17053272877988457729565734665976386381529249704559037546969 : Int) * (25739646638896334089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (438945217916097620011181967906644457860162001039415550529145832006601253326241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F00AtanP3 * (q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (438945217916097620011181967906644457860162001039415550529145832006601253326241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (438945217916097620011181967906644457860162001039415550529145832006601253326241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (438945217916097620011181967906644457860162001039415550529145832006601253326241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F00AtanP3 * (q11EdgeS005G000082F00AtanDown ^ 2)) = q11EdgeS005G000082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00AtanDown ^ 2) 3 q11EdgeS005G000082F00AtanP3 q11EdgeS005G000082F00AtanP4 q11EdgeS005G000082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b31b30668a1180c : q11EdgeS005G000082F00AtanP5 = N3.frac (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanP5_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP5 = N3.frac (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b31b30668a1180c
  have hBridge2 : q11EdgeS005G000082F00AtanP4 = N3.frac (438945217916097620011181967906644457860162001039415550529145832006601253326241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_37503d48f4b261ad
  have hBridge3 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge10 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (438945217916097620011181967906644457860162001039415550529145832006601253326241 : Int) * (25739646638896334089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F00AtanP4 * (q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F00AtanP4 * (q11EdgeS005G000082F00AtanDown ^ 2)) = q11EdgeS005G000082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00AtanDown ^ 2) 4 q11EdgeS005G000082F00AtanP4 q11EdgeS005G000082F00AtanP5 q11EdgeS005G000082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9cf2b35105d83679 : q11EdgeS005G000082F00AtanP6 = N3.frac (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanP6_exact : (q11EdgeS005G000082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G000082F00AtanP6 = N3.frac (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cf2b35105d83679
  have hBridge2 : q11EdgeS005G000082F00AtanP5 = N3.frac (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b31b30668a1180c
  have hBridge3 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073425533 : Int) * (5073425533 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25739646638896334089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F00AtanDown ^ 2) = (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanDown) := pow_two q11EdgeS005G000082F00AtanDown
  have hBridge10 : (q11EdgeS005G000082F00AtanDown ^ 2) = N3.frac (25739646638896334089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11298294802993701033022353301302275876638480921372532177256529226396402141265149449214192446529449 : Int) * (25739646638896334089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F00AtanP5 * (q11EdgeS005G000082F00AtanDown ^ 2)) = N3.frac (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F00AtanP5 * (q11EdgeS005G000082F00AtanDown ^ 2)) = q11EdgeS005G000082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F00AtanDown ^ 2) 5 q11EdgeS005G000082F00AtanP5 q11EdgeS005G000082F00AtanP6 q11EdgeS005G000082F00AtanP5_exact hBridge19
def q11EdgeS005G000082F00AtanSeries : QI := ⟨((15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977 : Rat) / (4095 * 2 ^ 507)), ((15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G000082F00AtanShifted : QI := ⟨((77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849 : Rat) / (390529632568359375 * 2 ^ 507)), ((15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS005G000082F00AtanPositive : QI := ⟨((35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373 : Rat) / (78105926513671875 * 2 ^ 507)), ((179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G000082F00AtanValue : QI := ⟨((1207176325863 : Rat) / 1099511627776), ((1207176325865 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3e50f3ab9316d5f0 : q11EdgeS005G000082F00AtanSeries.lo = N3.frac (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae2cbcb2328c4ad4 : q11EdgeS005G000082F00AtanSeries.hi = N3.frac (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanSeries_exact : atser q11EdgeS005G000082F00AtanRatio = q11EdgeS005G000082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082F00AtanRatio q11EdgeS005G000082F00AtanDown q11EdgeS005G000082F00AtanUp q11EdgeS005G000082F00AtanH0 q11EdgeS005G000082F00AtanP6 q11EdgeS005G000082F00AtanSeries
    q11EdgeS005G000082F00AtanDown_exact q11EdgeS005G000082F00AtanUp_exact q11EdgeS005G000082F00AtanH0_exact q11EdgeS005G000082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F00AtanDown = N3.frac (5073425533) (549755813888) := by simp only [q11EdgeS005G000082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F00AtanUp = N3.frac (10146851067) (1099511627776) := by simp only [q11EdgeS005G000082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F00AtanH0 = N3.frac (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9488fc2c5b4dd94
  have hBridge7 : q11EdgeS005G000082F00AtanP6 = N3.frac (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cf2b35105d83679
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (5073425533 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (5073425533 : Int) * (794321895864858138274106203164816687552843988583266400509425922064739809324214423414328095195257501708648426252048357447 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (4029932987901738396142694963890066389895081978443904252885525680175319027627020930917125196202874029678448052667409630222320494251 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanH0) = N3.frac (4029932987901738396142694963890066389895081978443904252885525680175319027627020930917125196202874029678448052667409630222320494251) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5073425533 : Int) * (290814115851136735909305736618885776252825096150747069380870171824487310874155398953202187387206981673273116881086961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) = N3.frac (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) / (13 : Rat)) = N3.frac (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((4029932987901738396142694963890066389895081978443904252885525680175319027627020930917125196202874029678448052667409630222320494251 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanH0) - ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) / (13 : Rat))) = N3.frac (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((4029932987901738396142694963890066389895081978443904252885525680175319027627020930917125196202874029678448052667409630222320494251 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1475423760715977143036549696465628187251607906194380198821829231492451117623448550858977449601706458377046894866999912730775213 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (15833642631271206847806328921606143986358296342566900638301224318609890172080481170099560636331150652756849568901081965202833926243481094978306657266323167 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanH0) + ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) / (13 : Rat))) = N3.frac (15833642631271206847806328921606143986358296342566900638301224318609890172080481170099560636331150652756849568901081965202833926243481094978306657266323167) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10146851067 : Int) * 549755813888 - (5073425533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082F00AtanUp - q11EdgeS005G000082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((15833642631271206847806328921606143986358296342566900638301224318609890172080481170099560636331150652756849568901081965202833926243481094978306657266323167 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanH0) + ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F00AtanUp - q11EdgeS005G000082F00AtanDown)) = N3.frac (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082F00AtanSeries.lo = N3.frac (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e50f3ab9316d5f0
  have hBridge52 : q11EdgeS005G000082F00AtanSeries.hi = N3.frac (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae2cbcb2328c4ad4
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanH0) - ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) / (13 : Rat))) = q11EdgeS005G000082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanH0) + ((q11EdgeS005G000082F00AtanDown * q11EdgeS005G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F00AtanUp - q11EdgeS005G000082F00AtanDown)) = q11EdgeS005G000082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3f959f33ea2cd1a2 : q11EdgeS005G000082F00AtanShifted.lo = N3.frac (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dab15ae4e949ade4 : q11EdgeS005G000082F00AtanShifted.hi = N3.frac (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanShifted_exact : atanS q11EdgeS005G000082F00AtanReduced = q11EdgeS005G000082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082F00AtanReduced q11EdgeS005G000082F00AtanRatio q11EdgeS005G000082F00AtanIndex q11EdgeS005G000082F00AtanSeries q11EdgeS005G000082F00AtanShifted
    q11EdgeS005G000082F00AtanIndex_exact q11EdgeS005G000082F00AtanRatio_exact q11EdgeS005G000082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F00AtanSeries.lo = N3.frac (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e50f3ab9316d5f0
  have hBridge9 : q11EdgeS005G000082F00AtanSeries.hi = N3.frac (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae2cbcb2328c4ad4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (15833642631271206847806327992089174735292696229540591864955466350096909269620955912347144796086946549984262527745288716127765148703937328768361636877938977 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G000082F00AtanSeries.lo) = N3.frac (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (15833642632831700050143241542151510277374289509319892507711997861428279789959619020498357049220878862234998936808734709702609331609308665828732136798703327 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G000082F00AtanSeries.hi) = N3.frac (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082F00AtanShifted.lo = N3.frac (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f959f33ea2cd1a2
  have hBridge21 : q11EdgeS005G000082F00AtanShifted.hi = N3.frac (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dab15ae4e949ade4
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G000082F00AtanSeries.lo) = q11EdgeS005G000082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G000082F00AtanSeries.hi) = q11EdgeS005G000082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_df8bd2e2722d09a2 : q11EdgeS005G000082F00AtanPositive.lo = N3.frac (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_188b67a1bbc91169 : q11EdgeS005G000082F00AtanPositive.hi = N3.frac (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F00AtanPositive_exact : atanP q11EdgeS005G000082F00AtanMagnitude = q11EdgeS005G000082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082F00AtanMagnitude q11EdgeS005G000082F00AtanReduced q11EdgeS005G000082F00AtanShifted q11EdgeS005G000082F00AtanPositive
    q11EdgeS005G000082F00AtanReduced_exact q11EdgeS005G000082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F00AtanMagnitude = N3.frac (319901194769142679487) (163657967262500000000) := by simp only [q11EdgeS005G000082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 163657967262500000000 < (319901194769142679487 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082F00AtanShifted.lo = N3.frac (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f959f33ea2cd1a2
  have hBridge24 : q11EdgeS005G000082F00AtanShifted.hi = N3.frac (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dab15ae4e949ade4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) - (15475294731445932175434337248596709479313864057666774976226409268473268464288833216535962096196219699670563627156929422530792827479557634030844601437715484615995095587363 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F00AtanShifted.hi) = N3.frac (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (77376473657080840648208531071484564274252224837811599431914974179148291997920241721293274670142646490397424224360297145022905163393264585418299066805442997189736460352849 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F00AtanShifted.lo) = N3.frac (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082F00AtanPositive.lo = N3.frac (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df8bd2e2722d09a2
  have hBridge46 : q11EdgeS005G000082F00AtanPositive.hi = N3.frac (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_188b67a1bbc91169
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F00AtanShifted.hi) = q11EdgeS005G000082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F00AtanShifted.lo) = q11EdgeS005G000082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082F00AtanValue_exact : atanI q11EdgeS005G000082F00AtanArgument = q11EdgeS005G000082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082F00AtanArgument q11EdgeS005G000082F00AtanMagnitude q11EdgeS005G000082F00AtanPositive q11EdgeS005G000082F00AtanValue
    q11EdgeS005G000082F00AtanMagnitude_exact q11EdgeS005G000082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F00AtanArgument = N3.frac (319901194769142679487) (163657967262500000000) := by simp only [q11EdgeS005G000082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 163657967262500000000 ≤ (319901194769142679487 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F00AtanPositive.lo = N3.frac (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df8bd2e2722d09a2
  have hBridge10 : q11EdgeS005G000082F00AtanPositive.hi = N3.frac (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_188b67a1bbc91169
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1207176325863 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17549812651164194319173581803074971004212023873686966798927307779242461308386543704811395452031880628698900541236644950810610269924027554095495596378617595814998806888448 rfl
  have hInt13 : (35930451403276406536330951786971025022038747834050036453744698523324976284878207028067655507896214940525363277135180605901001418480430148744154892477889416270645795153373 : Int) * 1099511627776 < ((1207176325863 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15176101751508415440845978276292750012211680175498458769759406459902235704008823244033797487603318403363797143095284958326949948717087398427405576664582404185001193111551 rfl
  have hBridge14 : (rdn q11EdgeS005G000082F00AtanPositive.lo) = N3.frac (1207176325863) 1099511627776 := root129_rdn_cert (1207176325863 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1207176325865 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87749064335296771523004580417385062286678514829599146830717774190412812239240732236962252271214484444924614761467046975471097733977427109333954829476728779796254541479935 rfl
  have hInt17 : (179652257016530852911436061966420923476511323622756650743351157381072567387132127357703430775629410884303340120591132972937633508514972576185137408238609381056540522676911 : Int) * 1099511627776 ≤ (1207176325865 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75880507678066277277093219979453542795440005416327981012715797005310672822736102507263712426961510715388873660192602570216703359228147653280551035739271220203745458520064 rfl
  have hBridge18 : (rup q11EdgeS005G000082F00AtanPositive.hi) = N3.frac (1207176325865) 1099511627776 := root129_rup_cert (1207176325865 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082F00AtanValue.lo = N3.frac (1207176325863) (1099511627776) := by simp only [q11EdgeS005G000082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082F00AtanValue.hi = N3.frac (1207176325865) (1099511627776) := by simp only [q11EdgeS005G000082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1207176325863 : Int) * 1099511627776 = (1207176325863 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082F00AtanPositive.lo) = q11EdgeS005G000082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1207176325865 : Int) * 1099511627776 = (1207176325865 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082F00AtanPositive.hi) = q11EdgeS005G000082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082F00 : EV := ⟨⟨((475495465621 : Rat) / 549755813888), ((475495466333 : Rat) / 549755813888)⟩, ⟨((1874710484337 : Rat) / 2199023255552), ((937355242849 : Rat) / 1099511627776)⟩, ⟨((1207176325863 : Rat) / 1099511627776), ((1207176325865 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G000082F00AtU_exact : edge q11EdgeS005G000082F00U q11EdgeS005G000082Y = q11EdgeS005G000082F00 := by
  refine q11Edge082_exact q11EdgeS005G000082F00U q11EdgeS005G000082Y q11EdgeS005G000082F00LogArgument q11EdgeS005G000082F00AtanArgument q11EdgeS005G000082F00LogValue q11EdgeS005G000082F00AtanValue q11EdgeS005G000082F00
    q11EdgeS005G000082F00LogArgument_exact q11EdgeS005G000082F00AtanArgument_exact q11EdgeS005G000082F00LogValue_exact q11EdgeS005G000082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F00U = N3.frac (959703584307428038461) (459594294761086445000) := by simp only [q11EdgeS005G000082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (959703584307428038461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082F00LogValue.lo = N3.frac (1874710484337) (1099511627776) := by simp only [q11EdgeS005G000082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082F00LogValue.hi = N3.frac (937355242849) (549755813888) := by simp only [q11EdgeS005G000082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1874710484337 : Int) * (2199023255552 : Int) = (1874710484337 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) = N3.frac (1874710484337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (937355242849 : Int) * (1099511627776 : Int) = (937355242849 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) = N3.frac (937355242849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082F00AtanValue.lo = N3.frac (1207176325863) (1099511627776) := by simp only [q11EdgeS005G000082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082F00AtanValue.hi = N3.frac (1207176325865) (1099511627776) := by simp only [q11EdgeS005G000082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1874710484337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-324312771215 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) - (1 : Rat)) = N3.frac (-324312771215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (959703584307428038461 : Int) * (-324312771215 : Int) * (202131708459729962465679638528000 : Int) = (-62248825794342074732495702740023 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) - (1 : Rat))) = N3.frac (-62248825794342074732495702740023) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (1207176325863 : Int) * (3158307944683280663526244352 : Int) = (3704325442840347863625703125 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.lo) = N3.frac (3704325442840347863625703125) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-62248825794342074732495702740023 : Int) * 3158307944683280663526244352 + (3704325442840347863625703125 : Int) * 202131708459729962465679638528000) * (202131708459729962465679638528000 : Int) = (174828002547440188539549297259977 : Int) * 202131708459729962465679638528000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.lo)) = N3.frac (174828002547440188539549297259977) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((937355242849 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-162156384927 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) - (1 : Rat)) = N3.frac (-162156384927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (959703584307428038461 : Int) * (-162156384927 : Int) * (505329271149324906164199096320000 : Int) = (-155622063832776897710034476677347 : Int) * 459594294761086445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) - (1 : Rat))) = N3.frac (-155622063832776897710034476677347) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (1207176325865 : Int) * (3158307944683280663526244352 : Int) = (3704325442846485037398046875 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.hi) = N3.frac (3704325442846485037398046875) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-155622063832776897710034476677347 : Int) * 3158307944683280663526244352 + (3704325442846485037398046875 : Int) * 505329271149324906164199096320000) * (505329271149324906164199096320000 : Int) = (437070007022660708273653023322653 : Int) * 505329271149324906164199096320000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.hi)) = N3.frac (437070007022660708273653023322653) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (202131708459729962465679638528000 : Nat) := by decide +kernel
  have hInt79 : (950990931242 : Int) * 202131708459729962465679638528000 ≤ (174828002547440188539549297259977 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (174828002547440188539549297259977 : Int) * 1099511627776 < ((950990931242 : Int)+1) * 202131708459729962465679638528000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.lo))) = N3.frac (950990931242) 1099511627776 := root129_rdn_cert (950990931242 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (505329271149324906164199096320000 : Nat) := by decide +kernel
  have hInt83 : ((950990932666 : Int)-1) * 505329271149324906164199096320000 < (437070007022660708273653023322653 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (437070007022660708273653023322653 : Int) * 1099511627776 ≤ (950990932666 : Int) * 505329271149324906164199096320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.hi))) = N3.frac (950990932666) 1099511627776 := root129_rup_cert (950990932666 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082F00.g.lo = N3.frac (475495465621) (549755813888) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (950990931242 : Int) * 549755813888 = (475495465621 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.lo))) = q11EdgeS005G000082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082F00.g.hi = N3.frac (475495466333) (549755813888) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (950990932666 : Int) * 549755813888 = (475495466333 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F00AtanValue.hi))) = q11EdgeS005G000082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082F00.l.lo = N3.frac (1874710484337) (2199023255552) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1874710484337 : Int) * 2199023255552 = (1874710484337 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.lo) = q11EdgeS005G000082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082F00.l.hi = N3.frac (937355242849) (1099511627776) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (937355242849 : Int) * 1099511627776 = (937355242849 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F00LogValue.hi) = q11EdgeS005G000082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082F00.a.lo = N3.frac (1207176325863) (1099511627776) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1207176325863 : Int) * 1099511627776 = (1207176325863 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082F00AtanValue.lo = q11EdgeS005G000082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082F00.a.hi = N3.frac (1207176325865) (1099511627776) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1207176325865 : Int) * 1099511627776 = (1207176325865 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082F00AtanValue.hi = q11EdgeS005G000082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082F00_exact : edge (q11EdgeS005G000082X + frequencyEdge 0) q11EdgeS005G000082Y = q11EdgeS005G000082F00 := by
  rw [q11EdgeS005G000082F00U_exact]
  exact q11EdgeS005G000082F00AtU_exact

end Li2Lean.P0.Q11Data
end
