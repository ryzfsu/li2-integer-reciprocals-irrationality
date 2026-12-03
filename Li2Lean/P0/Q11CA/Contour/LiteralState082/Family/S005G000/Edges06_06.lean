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

def q11EdgeS005G000082P06U : Rat := ((270312142165798370961 : Rat) / 459594294761086445000)
def q11EdgeS005G000082P06LogArgument : Rat := ((314124026438704485311802366737321368063521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082P06AtanArgument : Rat := ((90104047388599456987 : Rat) / 163657967262500000000)
theorem q11EdgeS005G000082P06U_exact : q11EdgeS005G000082X - pinnedEdge 6 = q11EdgeS005G000082P06U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (32 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (270312142165798370961 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 6) = N3.frac (270312142165798370961) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P06U = N3.frac (270312142165798370961) (459594294761086445000) := by simp only [q11EdgeS005G000082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (270312142165798370961 : Int) * 459594294761086445000 = (270312142165798370961 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 6) = q11EdgeS005G000082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P06LogArgument_exact : q11EdgeS005G000082P06U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P06LogArgument := by
  have hBridge1 : q11EdgeS005G000082P06U = N3.frac (270312142165798370961) (459594294761086445000) := by simp only [q11EdgeS005G000082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270312142165798370961 : Int) * (270312142165798370961 : Int) * (211226915776940411304742236762738025000000 : Int) = (73068654202262789616646116737321368063521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06U * q11EdgeS005G000082P06U) = N3.frac (73068654202262789616646116737321368063521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06U ^ 2) = (q11EdgeS005G000082P06U * q11EdgeS005G000082P06U) := pow_two q11EdgeS005G000082P06U
  have hBridge8 : (q11EdgeS005G000082P06U ^ 2) = N3.frac (73068654202262789616646116737321368063521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((73068654202262789616646116737321368063521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (314124026438704485311802366737321368063521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P06U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P06LogArgument = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (314124026438704485311802366737321368063521 : Int) * 211226915776940411304742236762738025000000 = (314124026438704485311802366737321368063521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P06U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P06AtanArgument_exact : q11EdgeS005G000082P06U / q11EdgeS005G000082Y = q11EdgeS005G000082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P06U = N3.frac (270312142165798370961) (459594294761086445000) := by simp only [q11EdgeS005G000082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270312142165798370961 : Int) * 91918858952217289 * (163657967262500000000 : Int) = (90104047388599456987 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06U / q11EdgeS005G000082Y) = N3.frac (90104047388599456987) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P06AtanArgument = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90104047388599456987 : Int) * 163657967262500000000 = (90104047388599456987 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P06U / q11EdgeS005G000082Y) = q11EdgeS005G000082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P06LogK : Int := 1
def q11EdgeS005G000082P06LogDown : Rat := ((408781970757 : Rat) / 549755813888)
def q11EdgeS005G000082P06LogUp : Rat := ((817563941515 : Rat) / 1099511627776)
def q11EdgeS005G000082P06LogY : Rat := ((-140973843131 : Rat) / 958537784645)
theorem q11EdgeS005G000082P06LogK_exact : logRed q11EdgeS005G000082P06LogArgument = q11EdgeS005G000082P06LogK := by
  have hBridge1 : q11EdgeS005G000082P06LogArgument = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (100203531721279313866093956635998713478881 : Int) * 314124026438704485311802366737321368063521 + (-149016694827406888851569879929441089065444 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P06LogArgument.num = (314124026438704485311802366737321368063521 : Int) ∧ q11EdgeS005G000082P06LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (100203531721279313866093956635998713478881) (-149016694827406888851569879929441089065444) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 314124026438704485311802366737321368063521 := by decide +kernel
  have hInt6 : (314124026438704485311802366737321368063521 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 314124026438704485311802366737321368063521 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (314124026438704485311802366737321368063521 : Int) * 1 * (211226915776940411304742236762738025000000 : Int) = (314124026438704485311802366737321368063521 : Int) * 211226915776940411304742236762738025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P06LogArgument / pow2z (0 : Int)) = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 211226915776940411304742236762738025000000 < (314124026438704485311802366737321368063521 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G000082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 137 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 314124026438704485311802366737321368063521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G000082P06LogArgument (0) he hBridge42
theorem q11EdgeS005G000082P06LogDown_exact : rdn (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK) = q11EdgeS005G000082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogArgument = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (314124026438704485311802366737321368063521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (314124026438704485311802366737321368063521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK) = N3.frac (314124026438704485311802366737321368063521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (422453831553880822609484473525476050000000 : Nat) := by decide +kernel
  have hInt17 : (817563941514 : Int) * 422453831553880822609484473525476050000000 ≤ (314124026438704485311802366737321368063521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (314124026438704485311802366737321368063521 : Int) * 1099511627776 < ((817563941514 : Int)+1) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK)) = N3.frac (817563941514) 1099511627776 := root129_rdn_cert (817563941514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P06LogDown = N3.frac (408781970757) (549755813888) := by simp only [q11EdgeS005G000082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (817563941514 : Int) * 549755813888 = (408781970757 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK)) = q11EdgeS005G000082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P06LogUp_exact : rup (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK) = q11EdgeS005G000082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogArgument = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (314124026438704485311802366737321368063521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (314124026438704485311802366737321368063521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK) = N3.frac (314124026438704485311802366737321368063521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (422453831553880822609484473525476050000000 : Nat) := by decide +kernel
  have hInt17 : ((817563941515 : Int)-1) * 422453831553880822609484473525476050000000 < (314124026438704485311802366737321368063521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (314124026438704485311802366737321368063521 : Int) * 1099511627776 ≤ (817563941515 : Int) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK)) = N3.frac (817563941515) 1099511627776 := root129_rup_cert (817563941515 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P06LogUp = N3.frac (817563941515) (1099511627776) := by simp only [q11EdgeS005G000082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (817563941515 : Int) * 1099511627776 = (817563941515 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P06LogArgument / pow2z q11EdgeS005G000082P06LogK)) = q11EdgeS005G000082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P06LogY_exact : logCoordinate q11EdgeS005G000082P06LogDown = q11EdgeS005G000082P06LogY := by
  have hBridge1 : q11EdgeS005G000082P06LogDown = N3.frac (408781970757) (549755813888) := by simp only [q11EdgeS005G000082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((408781970757 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140973843131 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P06LogDown - (1 : Rat)) = N3.frac (-140973843131) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((408781970757 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958537784645 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P06LogDown + (1 : Rat)) = N3.frac (958537784645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-140973843131 : Int) * 549755813888 * (958537784645 : Int) = (-140973843131 : Int) * 549755813888 * (958537784645 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P06LogDown - (1 : Rat)) / (q11EdgeS005G000082P06LogDown + (1 : Rat))) = N3.frac (-140973843131) (958537784645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P06LogDown = ((q11EdgeS005G000082P06LogDown - (1 : Rat)) / (q11EdgeS005G000082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P06LogDown = N3.frac (-140973843131) (958537784645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-140973843131 : Int) * 958537784645 = (-140973843131 : Int) * 958537784645 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P06LogDown = q11EdgeS005G000082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P06LogH0 : Rat := ((5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044 : Rat) / 5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625)
def q11EdgeS005G000082P06LogH1 : Rat := ((2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779 : Rat) / 6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625)
def q11EdgeS005G000082P06LogH2 : Rat := ((1418076372850124436424237896667233676212761781237312104948251274012205664 : Rat) / 6980683239472950835751297957014258227710731765300259472135356565270140625)
def q11EdgeS005G000082P06LogH3 : Rat := ((1103961937788830921793940851402103786592576968699 : Rat) / 7597653051913002954221592358077581888694583205625)
def q11EdgeS005G000082P06LogH4 : Rat := ((935054922776154776225884 : Rat) / 8269152161329299579984225)
def q11EdgeS005G000082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P06LogP1 : Rat := ((19873624447123795883161 : Rat) / 918794684592144397776025)
def q11EdgeS005G000082P06LogP2 : Rat := ((394960948665316601589068135894621611963351921 : Rat) / 844183672434778106024621373119731320966064800625)
def q11EdgeS005G000082P06LogP3 : Rat := ((7849305565054242573789592806367464149215497052532933281226040902281 : Rat) / 775631471052550092861255328557139803078970196144473274681706285030015625)
def q11EdgeS005G000082P06LogP4 : Rat := ((155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241 : Rat) / 712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625)
def q11EdgeS005G000082P06LogP5 : Rat := ((3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801 : Rat) / 654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625)
def q11EdgeS005G000082P06LogP6 : Rat := ((61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961 : Rat) / 601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625)
theorem q11EdgeS005G000082P06LogH6_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 6 0 = q11EdgeS005G000082P06LogH6 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P06LogH5_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 5 1 = q11EdgeS005G000082P06LogH5 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19873624447123795883161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918794684592144397776025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH6)) = q11EdgeS005G000082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 5 0 q11EdgeS005G000082P06LogH6 q11EdgeS005G000082P06LogH5 q11EdgeS005G000082P06LogH6_exact hBridge32
theorem q11EdgeS005G000082P06LogH4_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 4 2 = q11EdgeS005G000082P06LogH4 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH4 = N3.frac (935054922776154776225884) (8269152161329299579984225) := by simp only [q11EdgeS005G000082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19873624447123795883161 : Int) * (1 : Int) * (918794684592144397776025 : Int) = (1806693131556708716651 : Int) * 918794684592144397776025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH5) = N3.frac (1806693131556708716651) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8269152161329299579984225 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 918794684592144397776025 + (1806693131556708716651 : Int) * 9) * (8269152161329299579984225 : Int) = (935054922776154776225884 : Int) * 9 * 918794684592144397776025 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH5)) = N3.frac (935054922776154776225884) (8269152161329299579984225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8269152161329299579984225 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8269152161329299579984225 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (935054922776154776225884 : Int) * 8269152161329299579984225 = (935054922776154776225884 : Int) * 8269152161329299579984225 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH5)) = q11EdgeS005G000082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 4 1 q11EdgeS005G000082P06LogH5 q11EdgeS005G000082P06LogH4 q11EdgeS005G000082P06LogH5_exact hBridge32
theorem q11EdgeS005G000082P06LogH3_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 3 3 = q11EdgeS005G000082P06LogH3 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH3 = N3.frac (1103961937788830921793940851402103786592576968699) (7597653051913002954221592358077581888694583205625) := by simp only [q11EdgeS005G000082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P06LogH4 = N3.frac (935054922776154776225884) (8269152161329299579984225) := by simp only [q11EdgeS005G000082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8269152161329299579984225 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7597653051913002954221592358077581888694583205625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19873624447123795883161 : Int) * (935054922776154776225884 : Int) * (7597653051913002954221592358077581888694583205625 : Int) = (18582930372687642619427657391020659636207939324 : Int) * 918794684592144397776025 * 8269152161329299579984225 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH4) = N3.frac (18582930372687642619427657391020659636207939324) (7597653051913002954221592358077581888694583205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7597653051913002954221592358077581888694583205625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7597653051913002954221592358077581888694583205625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7597653051913002954221592358077581888694583205625 + (18582930372687642619427657391020659636207939324 : Int) * 7) * (7597653051913002954221592358077581888694583205625 : Int) = (1103961937788830921793940851402103786592576968699 : Int) * 7 * 7597653051913002954221592358077581888694583205625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH4)) = N3.frac (1103961937788830921793940851402103786592576968699) (7597653051913002954221592358077581888694583205625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7597653051913002954221592358077581888694583205625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7597653051913002954221592358077581888694583205625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1103961937788830921793940851402103786592576968699 : Int) * 7597653051913002954221592358077581888694583205625 = (1103961937788830921793940851402103786592576968699 : Int) * 7597653051913002954221592358077581888694583205625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH4)) = q11EdgeS005G000082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 3 2 q11EdgeS005G000082P06LogH4 q11EdgeS005G000082P06LogH3 q11EdgeS005G000082P06LogH4_exact hBridge32
theorem q11EdgeS005G000082P06LogH2_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 2 4 = q11EdgeS005G000082P06LogH2 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH2 = N3.frac (1418076372850124436424237896667233676212761781237312104948251274012205664) (6980683239472950835751297957014258227710731765300259472135356565270140625) := by simp only [q11EdgeS005G000082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P06LogH3 = N3.frac (1103961937788830921793940851402103786592576968699) (7597653051913002954221592358077581888694583205625) := by simp only [q11EdgeS005G000082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7597653051913002954221592358077581888694583205625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19873624447123795883161 : Int) * (1103961937788830921793940851402103786592576968699 : Int) * (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) = (21939724955534269273978305264382030670615428177260210521179960958177539 : Int) * 918794684592144397776025 * 7597653051913002954221592358077581888694583205625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH3) = N3.frac (21939724955534269273978305264382030670615428177260210521179960958177539) (6980683239472950835751297957014258227710731765300259472135356565270140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6980683239472950835751297957014258227710731765300259472135356565270140625 + (21939724955534269273978305264382030670615428177260210521179960958177539 : Int) * 5) * (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) = (1418076372850124436424237896667233676212761781237312104948251274012205664 : Int) * 5 * 6980683239472950835751297957014258227710731765300259472135356565270140625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH3)) = N3.frac (1418076372850124436424237896667233676212761781237312104948251274012205664) (6980683239472950835751297957014258227710731765300259472135356565270140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1418076372850124436424237896667233676212761781237312104948251274012205664 : Int) * 6980683239472950835751297957014258227710731765300259472135356565270140625 = (1418076372850124436424237896667233676212761781237312104948251274012205664 : Int) * 6980683239472950835751297957014258227710731765300259472135356565270140625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH3)) = q11EdgeS005G000082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 2 3 q11EdgeS005G000082P06LogH3 q11EdgeS005G000082P06LogH2 q11EdgeS005G000082P06LogH3_exact hBridge32
theorem q11EdgeS005G000082P06LogH1_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 1 5 = q11EdgeS005G000082P06LogH1 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH1 = N3.frac (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779) (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625) := by simp only [q11EdgeS005G000082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P06LogH2 = N3.frac (1418076372850124436424237896667233676212761781237312104948251274012205664) (6980683239472950835751297957014258227710731765300259472135356565270140625) := by simp only [q11EdgeS005G000082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6980683239472950835751297957014258227710731765300259472135356565270140625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19873624447123795883161 : Int) * (1418076372850124436424237896667233676212761781237312104948251274012205664 : Int) * (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) = (28182317271362872083679560203845680938727910160462631319915776720465730945131152216068446423904 : Int) * 918794684592144397776025 * 6980683239472950835751297957014258227710731765300259472135356565270140625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH2) = N3.frac (28182317271362872083679560203845680938727910160462631319915776720465730945131152216068446423904) (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 + (28182317271362872083679560203845680938727910160462631319915776720465730945131152216068446423904 : Int) * 3) * (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) = (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779 : Int) * 3 * 6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH2)) = N3.frac (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779) (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779 : Int) * 6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 = (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779 : Int) * 6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH2)) = q11EdgeS005G000082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 1 4 q11EdgeS005G000082P06LogH2 q11EdgeS005G000082P06LogH1 q11EdgeS005G000082P06LogH2_exact hBridge32
theorem q11EdgeS005G000082P06LogH0_exact : hsum (q11EdgeS005G000082P06LogY ^ 2) 0 6 = q11EdgeS005G000082P06LogH0 := by
  have hBridge1 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge8 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P06LogH0 = N3.frac (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044) (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625) := by simp only [q11EdgeS005G000082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P06LogH1 = N3.frac (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779) (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625) := by simp only [q11EdgeS005G000082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19873624447123795883161 : Int) * (2166120535687769092945196723658297685892502140643750551176682452671454765201183199235931447595779 : Int) * (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) = (43048666033461340609195322631926838687734920181108378144643717140325641812735393628093621301747140462368785651440777419 : Int) * 918794684592144397776025 * 6413814655249218662584551490363356014861322691449863759570300027852967102768156141059589003515625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH1) = N3.frac (43048666033461340609195322631926838687734920181108378144643717140325641812735393628093621301747140462368785651440777419) (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 + (43048666033461340609195322631926838687734920181108378144643717140325641812735393628093621301747140462368785651440777419 : Int) * 1) * (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) = (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044 : Int) * 1 * 5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH1)) = N3.frac (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044) (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044 : Int) * 5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 = (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044 : Int) * 5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P06LogY ^ 2) * q11EdgeS005G000082P06LogH1)) = q11EdgeS005G000082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 0 5 q11EdgeS005G000082P06LogH1 q11EdgeS005G000082P06LogH0 q11EdgeS005G000082P06LogH1_exact hBridge32
theorem q11EdgeS005G000082P06LogP0_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P06LogP0 := by
  have hBridge1 : q11EdgeS005G000082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P06LogP1_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P06LogP1 := by
  have hBridge1 : q11EdgeS005G000082P06LogP1 = N3.frac (19873624447123795883161) (918794684592144397776025) := by simp only [q11EdgeS005G000082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge10 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19873624447123795883161 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 1 * 918794684592144397776025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogP0 * (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19873624447123795883161 : Int) * 918794684592144397776025 = (19873624447123795883161 : Int) * 918794684592144397776025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P06LogP0 * (q11EdgeS005G000082P06LogY ^ 2)) = q11EdgeS005G000082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 0 q11EdgeS005G000082P06LogP0 q11EdgeS005G000082P06LogP1 q11EdgeS005G000082P06LogP0_exact hBridge19
theorem q11EdgeS005G000082P06LogP2_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P06LogP2 := by
  have hBridge1 : q11EdgeS005G000082P06LogP2 = N3.frac (394960948665316601589068135894621611963351921) (844183672434778106024621373119731320966064800625) := by simp only [q11EdgeS005G000082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P06LogP1 = N3.frac (19873624447123795883161) (918794684592144397776025) := by simp only [q11EdgeS005G000082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge10 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge9.trans hBridge8
  have hInt11 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (844183672434778106024621373119731320966064800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19873624447123795883161 : Int) * (19873624447123795883161 : Int) * (844183672434778106024621373119731320966064800625 : Int) = (394960948665316601589068135894621611963351921 : Int) * 918794684592144397776025 * 918794684592144397776025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogP1 * (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (394960948665316601589068135894621611963351921) (844183672434778106024621373119731320966064800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844183672434778106024621373119731320966064800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (844183672434778106024621373119731320966064800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (394960948665316601589068135894621611963351921 : Int) * 844183672434778106024621373119731320966064800625 = (394960948665316601589068135894621611963351921 : Int) * 844183672434778106024621373119731320966064800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P06LogP1 * (q11EdgeS005G000082P06LogY ^ 2)) = q11EdgeS005G000082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 1 q11EdgeS005G000082P06LogP1 q11EdgeS005G000082P06LogP2 q11EdgeS005G000082P06LogP1_exact hBridge19
theorem q11EdgeS005G000082P06LogP3_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P06LogP3 := by
  have hBridge1 : q11EdgeS005G000082P06LogP3 = N3.frac (7849305565054242573789592806367464149215497052532933281226040902281) (775631471052550092861255328557139803078970196144473274681706285030015625) := by simp only [q11EdgeS005G000082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P06LogP2 = N3.frac (394960948665316601589068135894621611963351921) (844183672434778106024621373119731320966064800625) := by simp only [q11EdgeS005G000082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge10 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge9.trans hBridge8
  have hInt11 : (844183672434778106024621373119731320966064800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (775631471052550092861255328557139803078970196144473274681706285030015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (394960948665316601589068135894621611963351921 : Int) * (19873624447123795883161 : Int) * (775631471052550092861255328557139803078970196144473274681706285030015625 : Int) = (7849305565054242573789592806367464149215497052532933281226040902281 : Int) * 844183672434778106024621373119731320966064800625 * 918794684592144397776025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogP2 * (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (7849305565054242573789592806367464149215497052532933281226040902281) (775631471052550092861255328557139803078970196144473274681706285030015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775631471052550092861255328557139803078970196144473274681706285030015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (775631471052550092861255328557139803078970196144473274681706285030015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7849305565054242573789592806367464149215497052532933281226040902281 : Int) * 775631471052550092861255328557139803078970196144473274681706285030015625 = (7849305565054242573789592806367464149215497052532933281226040902281 : Int) * 775631471052550092861255328557139803078970196144473274681706285030015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P06LogP2 * (q11EdgeS005G000082P06LogY ^ 2)) = q11EdgeS005G000082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 2 q11EdgeS005G000082P06LogP2 q11EdgeS005G000082P06LogP3 q11EdgeS005G000082P06LogP2_exact hBridge19
theorem q11EdgeS005G000082P06LogP4_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P06LogP4 := by
  have hBridge1 : q11EdgeS005G000082P06LogP4 = N3.frac (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241) (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625) := by simp only [q11EdgeS005G000082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P06LogP3 = N3.frac (7849305565054242573789592806367464149215497052532933281226040902281) (775631471052550092861255328557139803078970196144473274681706285030015625) := by simp only [q11EdgeS005G000082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge10 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge9.trans hBridge8
  have hInt11 : (775631471052550092861255328557139803078970196144473274681706285030015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7849305565054242573789592806367464149215497052532933281226040902281 : Int) * (19873624447123795883161 : Int) * (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 : Int) = (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241 : Int) * 775631471052550092861255328557139803078970196144473274681706285030015625 * 918794684592144397776025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogP3 * (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241) (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241 : Int) * 712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 = (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241 : Int) * 712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P06LogP3 * (q11EdgeS005G000082P06LogY ^ 2)) = q11EdgeS005G000082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 3 q11EdgeS005G000082P06LogP3 q11EdgeS005G000082P06LogP4 q11EdgeS005G000082P06LogP3_exact hBridge19
theorem q11EdgeS005G000082P06LogP5_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P06LogP5 := by
  have hBridge1 : q11EdgeS005G000082P06LogP5 = N3.frac (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801) (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625) := by simp only [q11EdgeS005G000082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P06LogP4 = N3.frac (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241) (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625) := by simp only [q11EdgeS005G000082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge10 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge9.trans hBridge8
  have hInt11 : (712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (155994150970606855810159495129091981133299990783123084073319679496180886977976385694390241 : Int) * (19873624447123795883161 : Int) * (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 : Int) = (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801 : Int) * 712646072805468740287172387818150668317924743494429306618922225316996344752017349006621000390625 * 918794684592144397776025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogP4 * (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801) (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801 : Int) * 654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 = (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801 : Int) * 654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P06LogP4 * (q11EdgeS005G000082P06LogY ^ 2)) = q11EdgeS005G000082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 4 q11EdgeS005G000082P06LogP4 q11EdgeS005G000082P06LogP5 q11EdgeS005G000082P06LogP4_exact hBridge19
theorem q11EdgeS005G000082P06LogP6_exact : (q11EdgeS005G000082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P06LogP6 := by
  have hBridge1 : q11EdgeS005G000082P06LogP6 = N3.frac (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961) (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625) := by simp only [q11EdgeS005G000082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P06LogP5 = N3.frac (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801) (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625) := by simp only [q11EdgeS005G000082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge10 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge9.trans hBridge8
  have hInt11 : (654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3100169172337772621741946374433839896018189282120749620674912205088127781579966625754781875319461533127974631801 : Int) * (19873624447123795883161 : Int) * (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 : Int) = (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961 : Int) * 654775423689131024312874177487464372362538401637590154444577818127960768974764892859065572058916577984206466906259765625 * 918794684592144397776025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P06LogP5 * (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961) (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961 : Int) * 601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 = (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961 : Int) * 601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P06LogP5 * (q11EdgeS005G000082P06LogY ^ 2)) = q11EdgeS005G000082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06LogY ^ 2) 5 q11EdgeS005G000082P06LogP5 q11EdgeS005G000082P06LogP6 q11EdgeS005G000082P06LogP5_exact hBridge19
def q11EdgeS005G000082P06LogPositive : QI := ⟨((436346588867 : Rat) / 1099511627776), ((436346588937 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082P06LogPositive_exact : logPos q11EdgeS005G000082P06LogArgument q11EdgeS005G000082P06LogK = q11EdgeS005G000082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P06LogArgument q11EdgeS005G000082P06LogK q11EdgeS005G000082P06LogDown q11EdgeS005G000082P06LogUp q11EdgeS005G000082P06LogY q11EdgeS005G000082P06LogH0 q11EdgeS005G000082P06LogP6 q11EdgeS005G000082P06LogPositive
    q11EdgeS005G000082P06LogDown_exact q11EdgeS005G000082P06LogUp_exact q11EdgeS005G000082P06LogY_exact q11EdgeS005G000082P06LogH0_exact q11EdgeS005G000082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P06LogDown = N3.frac (408781970757) (549755813888) := by simp only [q11EdgeS005G000082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P06LogUp = N3.frac (817563941515) (1099511627776) := by simp only [q11EdgeS005G000082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P06LogY = N3.frac (-140973843131) (958537784645) := by simp only [q11EdgeS005G000082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P06LogH0 = N3.frac (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044) (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625) := by simp only [q11EdgeS005G000082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P06LogP6 = N3.frac (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961) (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625) := by simp only [q11EdgeS005G000082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (408781970757 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958537784645 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-140973843131 : Int) * 1 < (0 : Int) * 958537784645 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082P06LogY) = N3.frac (140973843131) (958537784645) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140973843131) (958537784645))
  have hInt18 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-140973843131 : Int) * (5936027479235640559425062920019106189950580534919419768145844080291972562585619429359683769831996342320226987807778668044 : Int) * (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) = (-836824606679070552008689903636578275544924228972112350120132614104665508716501193191017795544062562586817455947526439530402978605764 : Int) * 958537784645 * 5892978813202179218815867597387179351262845614738311390001200363151646920772884035731590148530249201857858202156337890625 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0) = N3.frac (-836824606679070552008689903636578275544924228972112350120132614104665508716501193191017795544062562586817455947526439530402978605764) (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-836824606679070552008689903636578275544924228972112350120132614104665508716501193191017795544062562586817455947526439530402978605764 : Int) * (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) = (-1673649213358141104017379807273156551089848457944224700240265228209331017433002386382035591088125125173634911895052879060805957211528 : Int) * 1 * 5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) = N3.frac (-1673649213358141104017379807273156551089848457944224700240265228209331017433002386382035591088125125173634911895052879060805957211528) (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (576660336863656191459568531819917647107103979815492219374310287093346619814427880583715175628358095571651184898472202420616533733516042404928649766845703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (140973843131 : Int) * (61611597853591502297616090165019526983253163675120357816911114624952900570772523755601044580881575050122305551660721917426008591002961 : Int) * (576660336863656191459568531819917647107103979815492219374310287093346619814427880583715175628358095571651184898472202420616533733516042404928649766845703125 : Int) = (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * 958537784645 * 601604178887142852657085651050451864273680553586783035264090569587821487932376613405708230257594401782603903852675550279237405422307187744140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) = N3.frac (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891) (576660336863656191459568531819917647107103979815492219374310287093346619814427880583715175628358095571651184898472202420616533733516042404928649766845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (958537784645 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-140973843131 : Int) * (-140973843131 : Int) * (918794684592144397776025 : Int) = (19873624447123795883161 : Int) * 958537784645 * 958537784645 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) = N3.frac (19873624447123795883161) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082P06LogY ^ 2) = (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogY) := pow_two q11EdgeS005G000082P06LogY
  have hBridge39 : (q11EdgeS005G000082P06LogY ^ 2) = N3.frac (19873624447123795883161) (918794684592144397776025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 918794684592144397776025 - (19873624447123795883161 : Int) * 1) * (918794684592144397776025 : Int) = (898921060145020601892864 : Int) * 1 * 918794684592144397776025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2)) = N3.frac (898921060145020601892864) (918794684592144397776025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (576660336863656191459568531819917647107103979815492219374310287093346619814427880583715175628358095571651184898472202420616533733516042404928649766845703125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (918794684592144397776025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (564187113889507755853549565105717061475079507244799190495699533226197906675473004224648815204843634862741148434877561579234974658317272006996787200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (898921060145020601892864 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * 918794684592144397776025 * (564187113889507755853549565105717061475079507244799190495699533226197906675473004224648815204843634862741148434877561579234974658317272006996787200000000000 : Int) = (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * 576660336863656191459568531819917647107103979815492219374310287093346619814427880583715175628358095571651184898472202420616533733516042404928649766845703125 * (898921060145020601892864 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))) = N3.frac (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891) (564187113889507755853549565105717061475079507244799190495699533226197906675473004224648815204843634862741148434877561579234974658317272006996787200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (564187113889507755853549565105717061475079507244799190495699533226197906675473004224648815204843634862741148434877561579234974658317272006996787200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) = (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * 1 * 564187113889507755853549565105717061475079507244799190495699533226197906675473004224648815204843634862741148434877561579234974658317272006996787200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2)))) = N3.frac (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891) (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G000082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G000082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((817563941515 : Int) * 549755813888 - (408781970757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082P06LogUp - q11EdgeS005G000082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (817563941514 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (408781970757 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (817563941514 : Int) = (1 : Int) * 1099511627776 * (408781970757 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P06LogUp - q11EdgeS005G000082P06LogDown) / q11EdgeS005G000082P06LogDown) = N3.frac (1) (817563941514) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (56418711388950775585354956510571706147507950724479919049569953322619790667547300422464881520484363486274114843487756157923497465831727200699678720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1673649213358141104017379807273156551089848457944224700240265228209331017433002386382035591088125125173634911895052879060805957211528 : Int) * 282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 - (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * 5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125) * (56418711388950775585354956510571706147507950724479919049569953322619790667547300422464881520484363486274114843487756157923497465831727200699678720000000000 : Int) = (-16716428059323568936523485140636071678981690379007396938892983817250431092103877296499289796098317313509837968015229726841067971550333125732874450927899247 : Int) * 5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 * 282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) = N3.frac (-16716428059323568936523485140636071678981690379007396938892983817250431092103877296499289796098317313509837968015229726841067971550333125732874450927899247) (56418711388950775585354956510571706147507950724479919049569953322619790667547300422464881520484363486274114843487756157923497465831727200699678720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (56418711388950775585354956510571706147507950724479919049569953322619790667547300422464881520484363486274114843487756157923497465831727200699678720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2754819892038612089128659985867759089233786656468746047342282877081044466188833028440668042992400560853228263842175593648608274698814804721664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-16716428059323568936523485140636071678981690379007396938892983817250431092103877296499289796098317313509837968015229726841067971550333125732874450927899247 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 56418711388950775585354956510571706147507950724479919049569953322619790667547300422464881520484363486274114843487756157923497465831727200699678720000000000) * (2754819892038612089128659985867759089233786656468746047342282877081044466188833028440668042992400560853228263842175593648608274698814804721664000000000000000000000 : Int) = (1093263802282858258050420709658840675880798941580896310001523785628401713638546748942021171601547088471674598573071576516883940523808341927800964521358750623188013 : Int) * 56418711388950775585354956510571706147507950724479919049569953322619790667547300422464881520484363486274114843487756157923497465831727200699678720000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogK : Rat) * L2.lo)) = N3.frac (1093263802282858258050420709658840675880798941580896310001523785628401713638546748942021171601547088471674598573071576516883940523808341927800964521358750623188013) (2754819892038612089128659985867759089233786656468746047342282877081044466188833028440668042992400560853228263842175593648608274698814804721664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1673649213358141104017379807273156551089848457944224700240265228209331017433002386382035591088125125173634911895052879060805957211528 : Int) * 282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 + (8685623730862464749858756770185014700488953159995884770425817092108470103327526127407072641364936802804145365203869028121427670407509761970510891 : Int) * 5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125) * (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) = (-83582140279246597220892496203462844854538422494059078374473149545400521276302446275841396725677441284819316234467857903797601801508810287849352730698474453 : Int) * 5648642856566738146890018426973145685684776318649914161179921199986149129620876094797645442815291572718610819279478683625759814453125 * 282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) = N3.frac (-83582140279246597220892496203462844854538422494059078374473149545400521276302446275841396725677441284819316234467857903797601801508810287849352730698474453) (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (817563941514 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (10447909516472365849139806761216982619908879763792577601772213578262924197693944522678681763052659904865576822868102992208055086265134666796236800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-83582140279246597220892496203462844854538422494059078374473149545400521276302446275841396725677441284819316234467857903797601801508810287849352730698474453 : Int) * 817563941514 + (1 : Int) * 282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000) * (10447909516472365849139806761216982619908879763792577601772213578262924197693944522678681763052659904865576822868102992208055086265134666796236800000000000 : Int) = (-3095634825144502060646329141793550225162559108015549281212295201298699123839588170590497543147020119137007700944850920602554337152782988251222604840684239 : Int) * 282093556944753877926774782552858530737539753622399595247849766613098953337736502112324407602421817431370574217438780789617487329158636003498393600000000000 * 817563941514 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogUp - q11EdgeS005G000082P06LogDown) / q11EdgeS005G000082P06LogDown)) = N3.frac (-3095634825144502060646329141793550225162559108015549281212295201298699123839588170590497543147020119137007700944850920602554337152782988251222604840684239) (10447909516472365849139806761216982619908879763792577601772213578262924197693944522678681763052659904865576822868102992208055086265134666796236800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10447909516472365849139806761216982619908879763792577601772213578262924197693944522678681763052659904865576822868102992208055086265134666796236800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (102030366371800447745505925402509595897547653943286890642306773225223869118104926979284001592311131883452898660821318283281787951807955730432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3095634825144502060646329141793550225162559108015549281212295201298699123839588170590497543147020119137007700944850920602554337152782988251222604840684239 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10447909516472365849139806761216982619908879763792577601772213578262924197693944522678681763052659904865576822868102992208055086265134666796236800000000000) * (102030366371800447745505925402509595897547653943286890642306773225223869118104926979284001592311131883452898660821318283281787951807955730432000000000000000000000 : Int) = (40491251942809959009625185583320508320182270825757304245018274035430416011532676047030194676236328744379985972240351935292483665538895377632305475353485417324201 : Int) * 10447909516472365849139806761216982619908879763792577601772213578262924197693944522678681763052659904865576822868102992208055086265134666796236800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogUp - q11EdgeS005G000082P06LogDown) / q11EdgeS005G000082P06LogDown)) + ((q11EdgeS005G000082P06LogK : Rat) * L2.hi)) = N3.frac (40491251942809959009625185583320508320182270825757304245018274035430416011532676047030194676236328744379985972240351935292483665538895377632305475353485417324201) (102030366371800447745505925402509595897547653943286890642306773225223869118104926979284001592311131883452898660821318283281787951807955730432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2754819892038612089128659985867759089233786656468746047342282877081044466188833028440668042992400560853228263842175593648608274698814804721664000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (436346588867 : Int) * 2754819892038612089128659985867759089233786656468746047342282877081044466188833028440668042992400560853228263842175593648608274698814804721664000000000000000000000 ≤ (1093263802282858258050420709658840675880798941580896310001523785628401713638546748942021171601547088471674598573071576516883940523808341927800964521358750623188013 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1093263802282858258050420709658840675880798941580896310001523785628401713638546748942021171601547088471674598573071576516883940523808341927800964521358750623188013 : Int) * 1099511627776 < ((436346588867 : Int)+1) * 2754819892038612089128659985867759089233786656468746047342282877081044466188833028440668042992400560853228263842175593648608274698814804721664000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogK : Rat) * L2.lo))) = N3.frac (436346588867) 1099511627776 := root129_rdn_cert (436346588867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (102030366371800447745505925402509595897547653943286890642306773225223869118104926979284001592311131883452898660821318283281787951807955730432000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((436346588937 : Int)-1) * 102030366371800447745505925402509595897547653943286890642306773225223869118104926979284001592311131883452898660821318283281787951807955730432000000000000000000000 < (40491251942809959009625185583320508320182270825757304245018274035430416011532676047030194676236328744379985972240351935292483665538895377632305475353485417324201 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (40491251942809959009625185583320508320182270825757304245018274035430416011532676047030194676236328744379985972240351935292483665538895377632305475353485417324201 : Int) * 1099511627776 ≤ (436346588937 : Int) * 102030366371800447745505925402509595897547653943286890642306773225223869118104926979284001592311131883452898660821318283281787951807955730432000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogUp - q11EdgeS005G000082P06LogDown) / q11EdgeS005G000082P06LogDown)) + ((q11EdgeS005G000082P06LogK : Rat) * L2.hi))) = N3.frac (436346588937) 1099511627776 := root129_rup_cert (436346588937 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082P06LogPositive.lo = N3.frac (436346588867) (1099511627776) := by simp only [q11EdgeS005G000082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082P06LogPositive.hi = N3.frac (436346588937) (1099511627776) := by simp only [q11EdgeS005G000082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (436346588867 : Int) * 1099511627776 = (436346588867 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogK : Rat) * L2.lo))) = q11EdgeS005G000082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (436346588937 : Int) * 1099511627776 = (436346588937 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082P06LogY * q11EdgeS005G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P06LogY) * q11EdgeS005G000082P06LogP6) / ((1 : Rat) - (q11EdgeS005G000082P06LogY ^ 2))))) + ((q11EdgeS005G000082P06LogUp - q11EdgeS005G000082P06LogDown) / q11EdgeS005G000082P06LogDown)) + ((q11EdgeS005G000082P06LogK : Rat) * L2.hi))) = q11EdgeS005G000082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082P06LogValue : QI := ⟨((436346588867 : Rat) / 1099511627776), ((436346588937 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082P06LogValue_exact : logI q11EdgeS005G000082P06LogArgument = q11EdgeS005G000082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P06LogArgument q11EdgeS005G000082P06LogK q11EdgeS005G000082P06LogPositive q11EdgeS005G000082P06LogValue q11EdgeS005G000082P06LogK_exact q11EdgeS005G000082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P06LogArgument = N3.frac (314124026438704485311802366737321368063521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (314124026438704485311802366737321368063521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P06LogPositive.lo = N3.frac (436346588867) (1099511627776) := by simp only [q11EdgeS005G000082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P06LogPositive.hi = N3.frac (436346588937) (1099511627776) := by simp only [q11EdgeS005G000082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P06LogValue.lo = N3.frac (436346588867) (1099511627776) := by simp only [q11EdgeS005G000082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P06LogValue.hi = N3.frac (436346588937) (1099511627776) := by simp only [q11EdgeS005G000082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (436346588867 : Int) * 1099511627776 = (436346588867 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P06LogPositive.lo = q11EdgeS005G000082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (436346588937 : Int) * 1099511627776 = (436346588937 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P06LogPositive.hi = q11EdgeS005G000082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P06AtanMagnitude : Rat := ((90104047388599456987 : Rat) / 163657967262500000000)
def q11EdgeS005G000082P06AtanReduced : Rat := ((90104047388599456987 : Rat) / 163657967262500000000)
def q11EdgeS005G000082P06AtanRatio : Rat := ((16550127514698913974 : Rat) / 417419981913599456987)
def q11EdgeS005G000082P06AtanDown : Rat := ((2724632629 : Rat) / 68719476736)
def q11EdgeS005G000082P06AtanUp : Rat := ((43594122065 : Rat) / 1099511627776)
def q11EdgeS005G000082P06AtanIndex : Nat := 2
theorem q11EdgeS005G000082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P06AtanArgument = q11EdgeS005G000082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P06AtanArgument = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 163657967262500000000 ≤ (90104047388599456987 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P06AtanMagnitude = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (90104047388599456987 : Int) * 163657967262500000000 = (90104047388599456987 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P06AtanArgument = q11EdgeS005G000082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P06AtanMagnitude = q11EdgeS005G000082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P06AtanMagnitude = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (90104047388599456987 : Int) * 1 ≤ (1 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P06AtanReduced = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (90104047388599456987 : Int) * 163657967262500000000 = (90104047388599456987 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P06AtanMagnitude = q11EdgeS005G000082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P06AtanIndex_exact : atIdx q11EdgeS005G000082P06AtanReduced = q11EdgeS005G000082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P06AtanReduced = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 163657967262500000000 ≤ (90104047388599456987 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 163657967262500000000 ≤ (90104047388599456987 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (90104047388599456987 : Int) * 8 < (5 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G000082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G000082P06AtanIndex]
theorem q11EdgeS005G000082P06AtanRatio_exact : (q11EdgeS005G000082P06AtanReduced - (q11EdgeS005G000082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P06AtanReduced * ((q11EdgeS005G000082P06AtanIndex : Rat) / 4)) = q11EdgeS005G000082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P06AtanReduced = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G000082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G000082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((90104047388599456987 : Int) * 2 - (1 : Int) * 163657967262500000000) * (163657967262500000000 : Int) = (8275063757349456987 : Int) * 163657967262500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P06AtanReduced - ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8275063757349456987) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (90104047388599456987 : Int) * (1 : Int) * (327315934525000000000 : Int) = (90104047388599456987 : Int) * 163657967262500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P06AtanReduced * ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (90104047388599456987) (327315934525000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 327315934525000000000 + (90104047388599456987 : Int) * 1) * (327315934525000000000 : Int) = (417419981913599456987 : Int) * 1 * 327315934525000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P06AtanReduced * ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (417419981913599456987) (327315934525000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (417419981913599456987 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (417419981913599456987 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8275063757349456987 : Int) * 327315934525000000000 * (417419981913599456987 : Int) = (16550127514698913974 : Int) * 163657967262500000000 * (417419981913599456987 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P06AtanReduced - ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P06AtanReduced * ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16550127514698913974) (417419981913599456987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P06AtanRatio = N3.frac (16550127514698913974) (417419981913599456987) := by simp only [q11EdgeS005G000082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (417419981913599456987 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (417419981913599456987 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16550127514698913974 : Int) * 417419981913599456987 = (16550127514698913974 : Int) * 417419981913599456987 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P06AtanReduced - ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P06AtanReduced * ((q11EdgeS005G000082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P06AtanDown_exact : rdn q11EdgeS005G000082P06AtanRatio = q11EdgeS005G000082P06AtanDown := by
  have hBridge1 : q11EdgeS005G000082P06AtanRatio = N3.frac (16550127514698913974) (417419981913599456987) := by simp only [q11EdgeS005G000082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (417419981913599456987 : Nat) := by decide +kernel
  have hInt3 : (43594122064 : Int) * 417419981913599456987 ≤ (16550127514698913974 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16550127514698913974 : Int) * 1099511627776 < ((43594122064 : Int)+1) * 417419981913599456987 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P06AtanRatio) = N3.frac (43594122064) 1099511627776 := root129_rdn_cert (43594122064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43594122064 : Int) * 68719476736 = (2724632629 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P06AtanRatio) = q11EdgeS005G000082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P06AtanUp_exact : rup q11EdgeS005G000082P06AtanRatio = q11EdgeS005G000082P06AtanUp := by
  have hBridge1 : q11EdgeS005G000082P06AtanRatio = N3.frac (16550127514698913974) (417419981913599456987) := by simp only [q11EdgeS005G000082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (417419981913599456987 : Nat) := by decide +kernel
  have hInt3 : ((43594122065 : Int)-1) * 417419981913599456987 < (16550127514698913974 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16550127514698913974 : Int) * 1099511627776 ≤ (43594122065 : Int) * 417419981913599456987 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P06AtanRatio) = N3.frac (43594122065) 1099511627776 := root129_rup_cert (43594122065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P06AtanUp = N3.frac (43594122065) (1099511627776) := by simp only [q11EdgeS005G000082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43594122065 : Int) * 1099511627776 = (43594122065 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P06AtanRatio) = q11EdgeS005G000082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P06AtanH0 : Rat := ((8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G000082P06AtanH1 : Rat := ((573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G000082P06AtanH2 : Rat := ((72899569793410850487490398196063711056164891896291339493626390383373 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G000082P06AtanH3 : Rat := ((2205077852339566221234686110434458760887027215 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G000082P06AtanH4 : Rat := ((51879218704898994285887 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G000082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P06AtanP1 : Rat := ((7423622963011451641 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G000082P06AtanP2 : Rat := ((55110177896950924699183395706081592881 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G000082P06AtanP3 : Rat := ((409117182131451034253663740696255992903795914321381367721 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G000082P06AtanP4 : Rat := ((3037131707833578245492298704366555257140155013096620101642037795370229880161 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G000082P06AtanP5 : Rat := ((22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G000082P06AtanP6 : Rat := ((167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G000082P06AtanH6_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 6 0 = q11EdgeS005G000082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P06AtanH5_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 5 1 = q11EdgeS005G000082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7423622963011451641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH6)) = q11EdgeS005G000082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P06AtanDown ^ 2) 5 0 q11EdgeS005G000082P06AtanH6 q11EdgeS005G000082P06AtanH5 q11EdgeS005G000082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea83b5a98e8b6f75 : q11EdgeS005G000082P06AtanH4 = N3.frac (51879218704898994285887) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanH4_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 4 2 = q11EdgeS005G000082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH4 = N3.frac (51879218704898994285887) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ea83b5a98e8b6f75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7423622963011451641 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-7423622963011451641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH5) = N3.frac (-7423622963011451641) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-7423622963011451641 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51879218704898994285887 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH5)) = N3.frac (51879218704898994285887) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51879218704898994285887 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51879218704898994285887 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH5)) = q11EdgeS005G000082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P06AtanDown ^ 2) 4 1 q11EdgeS005G000082P06AtanH5 q11EdgeS005G000082P06AtanH4 q11EdgeS005G000082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_332d54e3e88b1256 : q11EdgeS005G000082P06AtanH3 = N3.frac (2205077852339566221234686110434458760887027215) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanH3_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 3 3 = q11EdgeS005G000082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH3 = N3.frac (2205077852339566221234686110434458760887027215) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_332d54e3e88b1256
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P06AtanH4 = N3.frac (51879218704898994285887) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ea83b5a98e8b6f75
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7423622963011451641 : Int) * (51879218704898994285887 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-385131759280781396764285508247004029290567 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH4) = N3.frac (-385131759280781396764285508247004029290567) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-385131759280781396764285508247004029290567 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2205077852339566221234686110434458760887027215 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH4)) = N3.frac (2205077852339566221234686110434458760887027215) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2205077852339566221234686110434458760887027215 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2205077852339566221234686110434458760887027215 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH4)) = q11EdgeS005G000082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P06AtanDown ^ 2) 3 2 q11EdgeS005G000082P06AtanH4 q11EdgeS005G000082P06AtanH3 q11EdgeS005G000082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f39b313b417ac96d : q11EdgeS005G000082P06AtanH2 = N3.frac (72899569793410850487490398196063711056164891896291339493626390383373) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanH2_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 2 4 = q11EdgeS005G000082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH2 = N3.frac (72899569793410850487490398196063711056164891896291339493626390383373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f39b313b417ac96d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P06AtanH3 = N3.frac (2205077852339566221234686110434458760887027215) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_332d54e3e88b1256
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7423622963011451641 : Int) * (2205077852339566221234686110434458760887027215 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-16369666579855978833358997743979708165881843257838921122223409815 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH3) = N3.frac (-16369666579855978833358997743979708165881843257838921122223409815) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-16369666579855978833358997743979708165881843257838921122223409815 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72899569793410850487490398196063711056164891896291339493626390383373 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH3)) = N3.frac (72899569793410850487490398196063711056164891896291339493626390383373) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72899569793410850487490398196063711056164891896291339493626390383373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72899569793410850487490398196063711056164891896291339493626390383373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH3)) = q11EdgeS005G000082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P06AtanDown ^ 2) 2 3 q11EdgeS005G000082P06AtanH3 q11EdgeS005G000082P06AtanH2 q11EdgeS005G000082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3276308354581177 : q11EdgeS005G000082P06AtanH1 = N3.frac (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanH1_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 1 5 = q11EdgeS005G000082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH1 = N3.frac (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_3276308354581177
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P06AtanH2 = N3.frac (72899569793410850487490398196063711056164891896291339493626390383373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f39b313b417ac96d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7423622963011451641 : Int) * (72899569793410850487490398196063711056164891896291339493626390383373 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-541178920312020775474622049515599756638631043427863933581713801444100307404995239965093 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH2) = N3.frac (-541178920312020775474622049515599756638631043427863933581713801444100307404995239965093) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-541178920312020775474622049515599756638631043427863933581713801444100307404995239965093 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH2)) = N3.frac (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH2)) = q11EdgeS005G000082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P06AtanDown ^ 2) 1 4 q11EdgeS005G000082P06AtanH2 q11EdgeS005G000082P06AtanH1 q11EdgeS005G000082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_984f9a0960433940 : q11EdgeS005G000082P06AtanH0 = N3.frac (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanH0_exact : hsum (-q11EdgeS005G000082P06AtanDown ^ 2) 0 6 = q11EdgeS005G000082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge8 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (-7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P06AtanH0 = N3.frac (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_984f9a0960433940
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P06AtanH1 = N3.frac (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_3276308354581177
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7423622963011451641 : Int) * (573867159132991550913991874560062470559388223127508749710154179510155118742071053500714587 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-4260173420257822968938174608476595535983564736791560814442604288708051170904030199219652914263443257693787267 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH1) = N3.frac (-4260173420257822968938174608476595535983564736791560814442604288708051170904030199219652914263443257693787267) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-4260173420257822968938174608476595535983564736791560814442604288708051170904030199219652914263443257693787267 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH1)) = N3.frac (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P06AtanDown ^ 2)) * q11EdgeS005G000082P06AtanH1)) = q11EdgeS005G000082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P06AtanDown ^ 2) 0 5 q11EdgeS005G000082P06AtanH1 q11EdgeS005G000082P06AtanH0 q11EdgeS005G000082P06AtanH1_exact hBridge33
theorem q11EdgeS005G000082P06AtanP0_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b28f3072740a76c3 : q11EdgeS005G000082P06AtanP1 = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanP1_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP1 = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b28f3072740a76c3
  have hBridge2 : q11EdgeS005G000082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge10 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7423622963011451641 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P06AtanP0 * (q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7423622963011451641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (7423622963011451641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P06AtanP0 * (q11EdgeS005G000082P06AtanDown ^ 2)) = q11EdgeS005G000082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06AtanDown ^ 2) 0 q11EdgeS005G000082P06AtanP0 q11EdgeS005G000082P06AtanP1 q11EdgeS005G000082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8f416632c40158c : q11EdgeS005G000082P06AtanP2 = N3.frac (55110177896950924699183395706081592881) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanP2_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP2 = N3.frac (55110177896950924699183395706081592881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f8f416632c40158c
  have hBridge2 : q11EdgeS005G000082P06AtanP1 = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b28f3072740a76c3
  have hBridge3 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge10 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7423622963011451641 : Int) * (7423622963011451641 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (55110177896950924699183395706081592881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P06AtanP1 * (q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (55110177896950924699183395706081592881) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55110177896950924699183395706081592881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (55110177896950924699183395706081592881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P06AtanP1 * (q11EdgeS005G000082P06AtanDown ^ 2)) = q11EdgeS005G000082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06AtanDown ^ 2) 1 q11EdgeS005G000082P06AtanP1 q11EdgeS005G000082P06AtanP2 q11EdgeS005G000082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb849b9d5e26f70f : q11EdgeS005G000082P06AtanP3 = N3.frac (409117182131451034253663740696255992903795914321381367721) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanP3_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP3 = N3.frac (409117182131451034253663740696255992903795914321381367721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fb849b9d5e26f70f
  have hBridge2 : q11EdgeS005G000082P06AtanP2 = N3.frac (55110177896950924699183395706081592881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f8f416632c40158c
  have hBridge3 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge10 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55110177896950924699183395706081592881 : Int) * (7423622963011451641 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (409117182131451034253663740696255992903795914321381367721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P06AtanP2 * (q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (409117182131451034253663740696255992903795914321381367721) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409117182131451034253663740696255992903795914321381367721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (409117182131451034253663740696255992903795914321381367721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P06AtanP2 * (q11EdgeS005G000082P06AtanDown ^ 2)) = q11EdgeS005G000082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06AtanDown ^ 2) 2 q11EdgeS005G000082P06AtanP2 q11EdgeS005G000082P06AtanP3 q11EdgeS005G000082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c5414e7495b618a : q11EdgeS005G000082P06AtanP4 = N3.frac (3037131707833578245492298704366555257140155013096620101642037795370229880161) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanP4_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP4 = N3.frac (3037131707833578245492298704366555257140155013096620101642037795370229880161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7c5414e7495b618a
  have hBridge2 : q11EdgeS005G000082P06AtanP3 = N3.frac (409117182131451034253663740696255992903795914321381367721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fb849b9d5e26f70f
  have hBridge3 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge10 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409117182131451034253663740696255992903795914321381367721 : Int) * (7423622963011451641 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (3037131707833578245492298704366555257140155013096620101642037795370229880161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P06AtanP3 * (q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (3037131707833578245492298704366555257140155013096620101642037795370229880161) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3037131707833578245492298704366555257140155013096620101642037795370229880161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (3037131707833578245492298704366555257140155013096620101642037795370229880161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P06AtanP3 * (q11EdgeS005G000082P06AtanDown ^ 2)) = q11EdgeS005G000082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06AtanDown ^ 2) 3 q11EdgeS005G000082P06AtanP3 q11EdgeS005G000082P06AtanP4 q11EdgeS005G000082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa65a6324bf0dded : q11EdgeS005G000082P06AtanP5 = N3.frac (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanP5_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP5 = N3.frac (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fa65a6324bf0dded
  have hBridge2 : q11EdgeS005G000082P06AtanP4 = N3.frac (3037131707833578245492298704366555257140155013096620101642037795370229880161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7c5414e7495b618a
  have hBridge3 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge10 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3037131707833578245492298704366555257140155013096620101642037795370229880161 : Int) * (7423622963011451641 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P06AtanP4 * (q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P06AtanP4 * (q11EdgeS005G000082P06AtanDown ^ 2)) = q11EdgeS005G000082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06AtanDown ^ 2) 4 q11EdgeS005G000082P06AtanP4 q11EdgeS005G000082P06AtanP5 q11EdgeS005G000082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd09cf2d16a42e14 : q11EdgeS005G000082P06AtanP6 = N3.frac (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanP6_exact : (q11EdgeS005G000082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P06AtanP6 = N3.frac (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cd09cf2d16a42e14
  have hBridge2 : q11EdgeS005G000082P06AtanP5 = N3.frac (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fa65a6324bf0dded
  have hBridge3 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2724632629 : Int) * (2724632629 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (7423622963011451641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P06AtanDown ^ 2) = (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanDown) := pow_two q11EdgeS005G000082P06AtanDown
  have hBridge10 : (q11EdgeS005G000082P06AtanDown ^ 2) = N3.frac (7423622963011451641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22546520687963538587681706927203495649141195387815066466131558575541721752292949071718076794201 : Int) * (7423622963011451641 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P06AtanP5 * (q11EdgeS005G000082P06AtanDown ^ 2)) = N3.frac (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P06AtanP5 * (q11EdgeS005G000082P06AtanDown ^ 2)) = q11EdgeS005G000082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P06AtanDown ^ 2) 5 q11EdgeS005G000082P06AtanP5 q11EdgeS005G000082P06AtanP6 q11EdgeS005G000082P06AtanP5_exact hBridge19
def q11EdgeS005G000082P06AtanSeries : QI := ⟨((1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131 : Rat) / (45045 * 2 ^ 468)), ((1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS005G000082P06AtanShifted : QI := ⟨((1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Rat) / (4295825958251953125 * 2 ^ 468)), ((329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS005G000082P06AtanPositive : QI := ⟨((1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Rat) / (4295825958251953125 * 2 ^ 468)), ((329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS005G000082P06AtanValue : QI := ⟨((553357237359 : Rat) / 1099511627776), ((553357237361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3c8b830c6d1e3aea : q11EdgeS005G000082P06AtanSeries.lo = N3.frac (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_751637ffab318740 : q11EdgeS005G000082P06AtanSeries.hi = N3.frac (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanSeries_exact : atser q11EdgeS005G000082P06AtanRatio = q11EdgeS005G000082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P06AtanRatio q11EdgeS005G000082P06AtanDown q11EdgeS005G000082P06AtanUp q11EdgeS005G000082P06AtanH0 q11EdgeS005G000082P06AtanP6 q11EdgeS005G000082P06AtanSeries
    q11EdgeS005G000082P06AtanDown_exact q11EdgeS005G000082P06AtanUp_exact q11EdgeS005G000082P06AtanH0_exact q11EdgeS005G000082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P06AtanDown = N3.frac (2724632629) (68719476736) := by simp only [q11EdgeS005G000082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P06AtanUp = N3.frac (43594122065) (1099511627776) := by simp only [q11EdgeS005G000082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P06AtanH0 = N3.frac (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_984f9a0960433940
  have hBridge7 : q11EdgeS005G000082P06AtanP6 = N3.frac (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cd09cf2d16a42e14
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 68719476736 ≤ (2724632629 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2724632629 : Int) * (8133439875891074311668112093266576204320756467230536791186320612070396220851214226402497376488960112747960904573 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (22160635671862531519434653628143604721407303852579089806451208758102252788289508435525237639068718181472613133815951112417 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanH0) = N3.frac (22160635671862531519434653628143604721407303852579089806451208758102252788289508435525237639068718181472613133815951112417) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2724632629 : Int) * (167376868715178877426968139944819817604832716876372644743237613935932373032456109809824998531228567506220620733841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) = N3.frac (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) / (13 : Rat)) = N3.frac (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((22160635671862531519434653628143604721407303852579089806451208758102252788289508435525237639068718181472613133815951112417 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanH0) - ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) / (13 : Rat))) = N3.frac (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((22160635671862531519434653628143604721407303852579089806451208758102252788289508435525237639068718181472613133815951112417 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (456040477841225677009108958637094334571955848488083867030450530029946459101629592798256175778062430484377863724057113097989 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1360458360766557782926237067044778335594173865282260508682024244171762295067818929447496342907297427719709323941719054438817627932967718377353901 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanH0) + ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) / (13 : Rat))) = N3.frac (1360458360766557782926237067044778335594173865282260508682024244171762295067818929447496342907297427719709323941719054438817627932967718377353901) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((43594122065 : Int) * 68719476736 - (2724632629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P06AtanUp - q11EdgeS005G000082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1360458360766557782926237067044778335594173865282260508682024244171762295067818929447496342907297427719709323941719054438817627932967718377353901 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanH0) + ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P06AtanUp - q11EdgeS005G000082P06AtanDown)) = N3.frac (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P06AtanSeries.lo = N3.frac (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c8b830c6d1e3aea
  have hBridge52 : q11EdgeS005G000082P06AtanSeries.hi = N3.frac (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_751637ffab318740
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanH0) - ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) / (13 : Rat))) = q11EdgeS005G000082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanH0) + ((q11EdgeS005G000082P06AtanDown * q11EdgeS005G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P06AtanUp - q11EdgeS005G000082P06AtanDown)) = q11EdgeS005G000082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_15191d545ba83d3a : q11EdgeS005G000082P06AtanShifted.lo = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_064817b9bb6d885e : q11EdgeS005G000082P06AtanShifted.hi = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanShifted_exact : atanS q11EdgeS005G000082P06AtanReduced = q11EdgeS005G000082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P06AtanReduced q11EdgeS005G000082P06AtanRatio q11EdgeS005G000082P06AtanIndex q11EdgeS005G000082P06AtanSeries q11EdgeS005G000082P06AtanShifted
    q11EdgeS005G000082P06AtanIndex_exact q11EdgeS005G000082P06AtanRatio_exact q11EdgeS005G000082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P06AtanSeries.lo = N3.frac (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c8b830c6d1e3aea
  have hBridge9 : q11EdgeS005G000082P06AtanSeries.hi = N3.frac (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_751637ffab318740
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1360458360766557779765876555605084393921048781927196770098370214149341096546796756339967381333004349627794025799746411182079032325251924608290131 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G000082P06AtanSeries.lo) = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1360458360797781509519155093382205752325355166637584085697100158578900858245015333650022444454756339500449565765568301213256733906226753612149421 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G000082P06AtanSeries.hi) = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P06AtanShifted.lo = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15191d545ba83d3a
  have hBridge21 : q11EdgeS005G000082P06AtanShifted.hi = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_064817b9bb6d885e
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G000082P06AtanSeries.lo) = q11EdgeS005G000082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G000082P06AtanSeries.hi) = q11EdgeS005G000082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b8e0c2228873e328 : q11EdgeS005G000082P06AtanPositive.lo = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7a2f73e35443d8c : q11EdgeS005G000082P06AtanPositive.hi = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P06AtanPositive_exact : atanP q11EdgeS005G000082P06AtanMagnitude = q11EdgeS005G000082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P06AtanMagnitude q11EdgeS005G000082P06AtanReduced q11EdgeS005G000082P06AtanShifted q11EdgeS005G000082P06AtanPositive
    q11EdgeS005G000082P06AtanReduced_exact q11EdgeS005G000082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P06AtanMagnitude = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (90104047388599456987 : Int) * 1 ≤ (1 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P06AtanShifted.lo = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15191d545ba83d3a
  have hBridge10 : q11EdgeS005G000082P06AtanShifted.hi = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_064817b9bb6d885e
  have hBridge11 : q11EdgeS005G000082P06AtanPositive.lo = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8e0c2228873e328
  have hBridge12 : q11EdgeS005G000082P06AtanPositive.hi = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c7a2f73e35443d8c
  have hInt13 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082P06AtanShifted.lo = q11EdgeS005G000082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082P06AtanShifted.hi = q11EdgeS005G000082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082P06AtanValue_exact : atanI q11EdgeS005G000082P06AtanArgument = q11EdgeS005G000082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P06AtanArgument q11EdgeS005G000082P06AtanMagnitude q11EdgeS005G000082P06AtanPositive q11EdgeS005G000082P06AtanValue
    q11EdgeS005G000082P06AtanMagnitude_exact q11EdgeS005G000082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P06AtanArgument = N3.frac (90104047388599456987) (163657967262500000000) := by simp only [q11EdgeS005G000082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 163657967262500000000 ≤ (90104047388599456987 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P06AtanPositive.lo = N3.frac (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8e0c2228873e328
  have hBridge10 : q11EdgeS005G000082P06AtanPositive.hi = N3.frac (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c7a2f73e35443d8c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (553357237359 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1903400698172296233021119745322329180213067166848345845677656786904869110603017023297094672403866931851577379237961118945133930439580659432163300578071756668928 rfl
  have hInt13 : (1647746571305085459902420320652826514611596009097129519265710715714692118681330599798984326018241524178015821478194420266510014727467444032855021785690190245603 : Int) * 1099511627776 < ((553357237359 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1370644335417265005458309347309187244782910342367678356860315815304320562703783922325732915536281049216877399337464879556472682596514058519836699421928243331071 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P06AtanPositive.lo) = N3.frac (553357237359) 1099511627776 := root129_rdn_cert (553357237359 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((553357237361 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 380680206631993036330791655461672305871089590712862821913417333099668459149792507166635780421531144332631982064530165403453167432738690526937189071118177140735 rfl
  have hInt17 : (329549314261612637363701101106970130727958553532849426139887133788472877693637319546729926723853335485860838714552556998804209022305658604886195560421526523961 : Int) * 1099511627776 ≤ (553357237361 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274128800085919211365094163064630979128105911130342018594177187342169475511567681957929737166498451881058973650555034296868155174480253063462810928881822859264 rfl
  have hBridge18 : (rup q11EdgeS005G000082P06AtanPositive.hi) = N3.frac (553357237361) 1099511627776 := root129_rup_cert (553357237361 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P06AtanValue.lo = N3.frac (553357237359) (1099511627776) := by simp only [q11EdgeS005G000082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P06AtanValue.hi = N3.frac (553357237361) (1099511627776) := by simp only [q11EdgeS005G000082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (553357237359 : Int) * 1099511627776 = (553357237359 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P06AtanPositive.lo) = q11EdgeS005G000082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (553357237361 : Int) * 1099511627776 = (553357237361 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P06AtanPositive.hi) = q11EdgeS005G000082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P06 : EV := ⟨⟨((72776162435 : Rat) / 1099511627776), ((36388081229 : Rat) / 549755813888)⟩, ⟨((436346588867 : Rat) / 2199023255552), ((436346588937 : Rat) / 2199023255552)⟩, ⟨((553357237359 : Rat) / 1099511627776), ((553357237361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G000082P06AtU_exact : edge q11EdgeS005G000082P06U q11EdgeS005G000082Y = q11EdgeS005G000082P06 := by
  refine q11Edge082_exact q11EdgeS005G000082P06U q11EdgeS005G000082Y q11EdgeS005G000082P06LogArgument q11EdgeS005G000082P06AtanArgument q11EdgeS005G000082P06LogValue q11EdgeS005G000082P06AtanValue q11EdgeS005G000082P06
    q11EdgeS005G000082P06LogArgument_exact q11EdgeS005G000082P06AtanArgument_exact q11EdgeS005G000082P06LogValue_exact q11EdgeS005G000082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P06U = N3.frac (270312142165798370961) (459594294761086445000) := by simp only [q11EdgeS005G000082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (270312142165798370961 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P06LogValue.lo = N3.frac (436346588867) (1099511627776) := by simp only [q11EdgeS005G000082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P06LogValue.hi = N3.frac (436346588937) (1099511627776) := by simp only [q11EdgeS005G000082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (436346588867 : Int) * (2199023255552 : Int) = (436346588867 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) = N3.frac (436346588867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (436346588937 : Int) * (2199023255552 : Int) = (436346588937 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) = N3.frac (436346588937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P06AtanValue.lo = N3.frac (553357237359) (1099511627776) := by simp only [q11EdgeS005G000082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P06AtanValue.hi = N3.frac (553357237361) (1099511627776) := by simp only [q11EdgeS005G000082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((436346588867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1762676666685 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1762676666685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (270312142165798370961 : Int) * (-1762676666685 : Int) * (202131708459729962465679638528000 : Int) = (-95294581143458261827467716026857 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) - (1 : Rat))) = N3.frac (-95294581143458261827467716026857) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (553357237359 : Int) * (3158307944683280663526244352 : Int) = (1698024761928124949245078125 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.lo) = N3.frac (1698024761928124949245078125) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-95294581143458261827467716026857 : Int) * 3158307944683280663526244352 + (1698024761928124949245078125 : Int) * 202131708459729962465679638528000) * (202131708459729962465679638528000 : Int) = (13379003619941734924217283973143 : Int) * 202131708459729962465679638528000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.lo)) = N3.frac (13379003619941734924217283973143) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((436346588937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1762676666615 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1762676666615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (270312142165798370961 : Int) * (-1762676666615 : Int) * (202131708459729962465679638528000 : Int) = (-95294581139673891837146538833403 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) - (1 : Rat))) = N3.frac (-95294581139673891837146538833403) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (553357237361 : Int) * (3158307944683280663526244352 : Int) = (1698024761934262123017421875 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.hi) = N3.frac (1698024761934262123017421875) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (202131708459729962465679638528000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-95294581139673891837146538833403 : Int) * 3158307944683280663526244352 + (1698024761934262123017421875 : Int) * 202131708459729962465679638528000) * (202131708459729962465679638528000 : Int) = (13379003624118884035968461166597 : Int) * 202131708459729962465679638528000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.hi)) = N3.frac (13379003624118884035968461166597) (202131708459729962465679638528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (202131708459729962465679638528000 : Nat) := by decide +kernel
  have hInt79 : (72776162435 : Int) * 202131708459729962465679638528000 ≤ (13379003619941734924217283973143 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13379003619941734924217283973143 : Int) * 1099511627776 < ((72776162435 : Int)+1) * 202131708459729962465679638528000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.lo))) = N3.frac (72776162435) 1099511627776 := root129_rdn_cert (72776162435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (202131708459729962465679638528000 : Nat) := by decide +kernel
  have hInt83 : ((72776162458 : Int)-1) * 202131708459729962465679638528000 < (13379003624118884035968461166597 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13379003624118884035968461166597 : Int) * 1099511627776 ≤ (72776162458 : Int) * 202131708459729962465679638528000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.hi))) = N3.frac (72776162458) 1099511627776 := root129_rup_cert (72776162458 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P06.g.lo = N3.frac (72776162435) (1099511627776) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72776162435 : Int) * 1099511627776 = (72776162435 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.lo))) = q11EdgeS005G000082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P06.g.hi = N3.frac (36388081229) (549755813888) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (72776162458 : Int) * 549755813888 = (36388081229 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P06AtanValue.hi))) = q11EdgeS005G000082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P06.l.lo = N3.frac (436346588867) (2199023255552) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (436346588867 : Int) * 2199023255552 = (436346588867 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.lo) = q11EdgeS005G000082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P06.l.hi = N3.frac (436346588937) (2199023255552) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (436346588937 : Int) * 2199023255552 = (436346588937 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P06LogValue.hi) = q11EdgeS005G000082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P06.a.lo = N3.frac (553357237359) (1099511627776) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (553357237359 : Int) * 1099511627776 = (553357237359 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P06AtanValue.lo = q11EdgeS005G000082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P06.a.hi = N3.frac (553357237361) (1099511627776) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (553357237361 : Int) * 1099511627776 = (553357237361 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P06AtanValue.hi = q11EdgeS005G000082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P06_exact : edge (q11EdgeS005G000082X - pinnedEdge 6) q11EdgeS005G000082Y = q11EdgeS005G000082P06 := by
  rw [q11EdgeS005G000082P06U_exact]
  exact q11EdgeS005G000082P06AtU_exact

end Li2Lean.P0.Q11Data
end
