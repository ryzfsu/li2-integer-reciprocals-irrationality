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

def q11EdgeS005G000082P04U : Rat := ((385210715856069982211 : Rat) / 459594294761086445000)
def q11EdgeS005G000082P04LogArgument : Rat := ((389442667846787581303085246172741856448521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082P04AtanArgument : Rat := ((385210715856069982211 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082P04U_exact : q11EdgeS005G000082X - pinnedEdge 4 = q11EdgeS005G000082P04U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (24 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (385210715856069982211 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 4) = N3.frac (385210715856069982211) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P04U = N3.frac (385210715856069982211) (459594294761086445000) := by simp only [q11EdgeS005G000082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (385210715856069982211 : Int) * 459594294761086445000 = (385210715856069982211 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 4) = q11EdgeS005G000082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P04LogArgument_exact : q11EdgeS005G000082P04U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P04LogArgument := by
  have hBridge1 : q11EdgeS005G000082P04U = N3.frac (385210715856069982211) (459594294761086445000) := by simp only [q11EdgeS005G000082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (385210715856069982211 : Int) * (385210715856069982211 : Int) * (211226915776940411304742236762738025000000 : Int) = (148387295610345885607928996172741856448521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04U * q11EdgeS005G000082P04U) = N3.frac (148387295610345885607928996172741856448521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04U ^ 2) = (q11EdgeS005G000082P04U * q11EdgeS005G000082P04U) := pow_two q11EdgeS005G000082P04U
  have hBridge8 : (q11EdgeS005G000082P04U ^ 2) = N3.frac (148387295610345885607928996172741856448521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((148387295610345885607928996172741856448521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (389442667846787581303085246172741856448521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P04U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (389442667846787581303085246172741856448521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P04LogArgument = N3.frac (389442667846787581303085246172741856448521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (389442667846787581303085246172741856448521 : Int) * 211226915776940411304742236762738025000000 = (389442667846787581303085246172741856448521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P04U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P04AtanArgument_exact : q11EdgeS005G000082P04U / q11EdgeS005G000082Y = q11EdgeS005G000082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P04U = N3.frac (385210715856069982211) (459594294761086445000) := by simp only [q11EdgeS005G000082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (385210715856069982211 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (385210715856069982211 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04U / q11EdgeS005G000082Y) = N3.frac (385210715856069982211) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P04AtanArgument = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (385210715856069982211 : Int) * 490973901787500000000 = (385210715856069982211 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P04U / q11EdgeS005G000082Y) = q11EdgeS005G000082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P04LogK : Int := 1
def q11EdgeS005G000082P04LogDown : Rat := ((63349635757 : Rat) / 68719476736)
def q11EdgeS005G000082P04LogUp : Rat := ((1013594172113 : Rat) / 1099511627776)
def q11EdgeS005G000082P04LogY : Rat := ((-5369840979 : Rat) / 132069112493)
theorem q11EdgeS005G000082P04LogK_exact : logRed q11EdgeS005G000082P04LogArgument = q11EdgeS005G000082P04LogK := by
  have hBridge1 : q11EdgeS005G000082P04LogArgument = N3.frac (389442667846787581303085246172741856448521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (89750074779700816777879343849110263493881 : Int) * 389442667846787581303085246172741856448521 + (-165473743879145958567497565880010712730787 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P04LogArgument.num = (389442667846787581303085246172741856448521 : Int) ∧ q11EdgeS005G000082P04LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (89750074779700816777879343849110263493881) (-165473743879145958567497565880010712730787) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 389442667846787581303085246172741856448521 := by decide +kernel
  have hInt6 : (389442667846787581303085246172741856448521 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 389442667846787581303085246172741856448521 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (389442667846787581303085246172741856448521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (389442667846787581303085246172741856448521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P04LogArgument / pow2z (1 : Int)) = N3.frac (389442667846787581303085246172741856448521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (422453831553880822609484473525476050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (389442667846787581303085246172741856448521 : Int) * 3 ≤ (4 : Int) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (422453831553880822609484473525476050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 422453831553880822609484473525476050000000 ≤ (389442667846787581303085246172741856448521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 389442667846787581303085246172741856448521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G000082P04LogDown_exact : rdn (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK) = q11EdgeS005G000082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogArgument = N3.frac (389442667846787581303085246172741856448521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (389442667846787581303085246172741856448521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (389442667846787581303085246172741856448521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK) = N3.frac (389442667846787581303085246172741856448521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (422453831553880822609484473525476050000000 : Nat) := by decide +kernel
  have hInt17 : (1013594172112 : Int) * 422453831553880822609484473525476050000000 ≤ (389442667846787581303085246172741856448521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (389442667846787581303085246172741856448521 : Int) * 1099511627776 < ((1013594172112 : Int)+1) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK)) = N3.frac (1013594172112) 1099511627776 := root129_rdn_cert (1013594172112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P04LogDown = N3.frac (63349635757) (68719476736) := by simp only [q11EdgeS005G000082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1013594172112 : Int) * 68719476736 = (63349635757 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK)) = q11EdgeS005G000082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P04LogUp_exact : rup (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK) = q11EdgeS005G000082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogArgument = N3.frac (389442667846787581303085246172741856448521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (389442667846787581303085246172741856448521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (389442667846787581303085246172741856448521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK) = N3.frac (389442667846787581303085246172741856448521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (422453831553880822609484473525476050000000 : Nat) := by decide +kernel
  have hInt17 : ((1013594172113 : Int)-1) * 422453831553880822609484473525476050000000 < (389442667846787581303085246172741856448521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (389442667846787581303085246172741856448521 : Int) * 1099511627776 ≤ (1013594172113 : Int) * 422453831553880822609484473525476050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK)) = N3.frac (1013594172113) 1099511627776 := root129_rup_cert (1013594172113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P04LogUp = N3.frac (1013594172113) (1099511627776) := by simp only [q11EdgeS005G000082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1013594172113 : Int) * 1099511627776 = (1013594172113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P04LogArgument / pow2z q11EdgeS005G000082P04LogK)) = q11EdgeS005G000082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P04LogY_exact : logCoordinate q11EdgeS005G000082P04LogDown = q11EdgeS005G000082P04LogY := by
  have hBridge1 : q11EdgeS005G000082P04LogDown = N3.frac (63349635757) (68719476736) := by simp only [q11EdgeS005G000082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((63349635757 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-5369840979 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P04LogDown - (1 : Rat)) = N3.frac (-5369840979) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((63349635757 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (132069112493 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P04LogDown + (1 : Rat)) = N3.frac (132069112493) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-5369840979 : Int) * 68719476736 * (132069112493 : Int) = (-5369840979 : Int) * 68719476736 * (132069112493 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P04LogDown - (1 : Rat)) / (q11EdgeS005G000082P04LogDown + (1 : Rat))) = N3.frac (-5369840979) (132069112493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P04LogDown = ((q11EdgeS005G000082P04LogDown - (1 : Rat)) / (q11EdgeS005G000082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P04LogDown = N3.frac (-5369840979) (132069112493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-5369840979 : Int) * 132069112493 = (-5369840979 : Int) * 132069112493 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P04LogDown = q11EdgeS005G000082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P04LogH0 : Rat := ((621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748 : Rat) / 621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865)
def q11EdgeS005G000082P04LogH1 : Rat := ((35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489 : Rat) / 106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155)
def q11EdgeS005G000082P04LogH2 : Rat := ((409083037699749306124519964574128795783940131356823125333457849553248 : Rat) / 2042999619787276515493973434417140405103222456420242181759414439919865)
def q11EdgeS005G000082P04LogH3 : Rat := ((3350861960292320072567766577628230246817535655 : Rat) / 23425871824876889476885545733394641527866734877)
def q11EdgeS005G000082P04LogH4 : Rat := ((192124271950833304531508 : Rat) / 1726782796994180178829851)
def q11EdgeS005G000082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P04LogP1 : Rat := ((28835192139747678441 : Rat) / 17442250474688688675049)
def q11EdgeS005G000082P04LogP2 : Rat := ((831468305736166298330404973649136190481 : Rat) / 304232101621777785414097996537592747115152401)
def q11EdgeS005G000082P04LogP3 : Rat := ((23975548354012821980187350496106492117494770056754513120121 : Rat) / 5306492518927990949334995933551014039229149237455174498076401142649)
def q11EdgeS005G000082P04LogP4 : Rat := ((691339543443770914083753125604724682720100136510527599075773117818185115011361 : Rat) / 92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801)
def q11EdgeS005G000082P04LogP5 : Rat := ((19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201 : Rat) / 1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249)
def q11EdgeS005G000082P04LogP6 : Rat := ((574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641 : Rat) / 28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201)
theorem q11EdgeS005G000082P04LogH6_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 6 0 = q11EdgeS005G000082P04LogH6 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P04LogH5_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 5 1 = q11EdgeS005G000082P04LogH5 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28835192139747678441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17442250474688688675049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH6)) = q11EdgeS005G000082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 5 0 q11EdgeS005G000082P04LogH6 q11EdgeS005G000082P04LogH5 q11EdgeS005G000082P04LogH6_exact hBridge32
theorem q11EdgeS005G000082P04LogH4_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 4 2 = q11EdgeS005G000082P04LogH4 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH4 = N3.frac (192124271950833304531508) (1726782796994180178829851) := by simp only [q11EdgeS005G000082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (191864755221575575425539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28835192139747678441 : Int) * (1 : Int) * (191864755221575575425539 : Int) = (28835192139747678441 : Int) * 17442250474688688675049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH5) = N3.frac (28835192139747678441) (191864755221575575425539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (191864755221575575425539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1726782796994180178829851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 191864755221575575425539 + (28835192139747678441 : Int) * 9) * (1726782796994180178829851 : Int) = (192124271950833304531508 : Int) * 9 * 191864755221575575425539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH5)) = N3.frac (192124271950833304531508) (1726782796994180178829851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1726782796994180178829851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1726782796994180178829851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (192124271950833304531508 : Int) * 1726782796994180178829851 = (192124271950833304531508 : Int) * 1726782796994180178829851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH5)) = q11EdgeS005G000082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 4 1 q11EdgeS005G000082P04LogH5 q11EdgeS005G000082P04LogH4 q11EdgeS005G000082P04LogH5_exact hBridge32
theorem q11EdgeS005G000082P04LogH3_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 3 3 = q11EdgeS005G000082P04LogH3 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH3 = N3.frac (3350861960292320072567766577628230246817535655) (23425871824876889476885545733394641527866734877) := by simp only [q11EdgeS005G000082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P04LogH4 = N3.frac (192124271950833304531508) (1726782796994180178829851) := by simp only [q11EdgeS005G000082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1726782796994180178829851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3346553117839555639555077961913520218266676411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28835192139747678441 : Int) * (192124271950833304531508 : Int) * (3346553117839555639555077961913520218266676411 : Int) = (615548921823490430384087959244289792979892 : Int) * 17442250474688688675049 * 1726782796994180178829851 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH4) = N3.frac (615548921823490430384087959244289792979892) (3346553117839555639555077961913520218266676411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3346553117839555639555077961913520218266676411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23425871824876889476885545733394641527866734877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3346553117839555639555077961913520218266676411 + (615548921823490430384087959244289792979892 : Int) * 7) * (23425871824876889476885545733394641527866734877 : Int) = (3350861960292320072567766577628230246817535655 : Int) * 7 * 3346553117839555639555077961913520218266676411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH4)) = N3.frac (3350861960292320072567766577628230246817535655) (23425871824876889476885545733394641527866734877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23425871824876889476885545733394641527866734877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23425871824876889476885545733394641527866734877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3350861960292320072567766577628230246817535655 : Int) * 23425871824876889476885545733394641527866734877 = (3350861960292320072567766577628230246817535655 : Int) * 23425871824876889476885545733394641527866734877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH4)) = q11EdgeS005G000082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 3 2 q11EdgeS005G000082P04LogH4 q11EdgeS005G000082P04LogH3 q11EdgeS005G000082P04LogH4_exact hBridge32
theorem q11EdgeS005G000082P04LogH2_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 2 4 = q11EdgeS005G000082P04LogH2 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH2 = N3.frac (409083037699749306124519964574128795783940131356823125333457849553248) (2042999619787276515493973434417140405103222456420242181759414439919865) := by simp only [q11EdgeS005G000082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P04LogH3 = N3.frac (3350861960292320072567766577628230246817535655) (23425871824876889476885545733394641527866734877) := by simp only [q11EdgeS005G000082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23425871824876889476885545733394641527866734877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (408599923957455303098794686883428081020644491284048436351882887983973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28835192139747678441 : Int) * (3350861960292320072567766577628230246817535655 : Int) * (408599923957455303098794686883428081020644491284048436351882887983973 : Int) = (96622748458800605145055538140142952659128014554937796314992313855 : Int) * 17442250474688688675049 * 23425871824876889476885545733394641527866734877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH3) = N3.frac (96622748458800605145055538140142952659128014554937796314992313855) (408599923957455303098794686883428081020644491284048436351882887983973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (408599923957455303098794686883428081020644491284048436351882887983973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2042999619787276515493973434417140405103222456420242181759414439919865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 408599923957455303098794686883428081020644491284048436351882887983973 + (96622748458800605145055538140142952659128014554937796314992313855 : Int) * 5) * (2042999619787276515493973434417140405103222456420242181759414439919865 : Int) = (409083037699749306124519964574128795783940131356823125333457849553248 : Int) * 5 * 408599923957455303098794686883428081020644491284048436351882887983973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH3)) = N3.frac (409083037699749306124519964574128795783940131356823125333457849553248) (2042999619787276515493973434417140405103222456420242181759414439919865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2042999619787276515493973434417140405103222456420242181759414439919865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2042999619787276515493973434417140405103222456420242181759414439919865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (409083037699749306124519964574128795783940131356823125333457849553248 : Int) * 2042999619787276515493973434417140405103222456420242181759414439919865 = (409083037699749306124519964574128795783940131356823125333457849553248 : Int) * 2042999619787276515493973434417140405103222456420242181759414439919865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH3)) = q11EdgeS005G000082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 2 3 q11EdgeS005G000082P04LogH3 q11EdgeS005G000082P04LogH2 q11EdgeS005G000082P04LogH3_exact hBridge32
theorem q11EdgeS005G000082P04LogH1_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 1 5 = q11EdgeS005G000082P04LogH1 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH1 = N3.frac (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489) (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155) := by simp only [q11EdgeS005G000082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P04LogH2 = N3.frac (409083037699749306124519964574128795783940131356823125333457849553248) (2042999619787276515493973434417140405103222456420242181759414439919865) := by simp only [q11EdgeS005G000082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2042999619787276515493973434417140405103222456420242181759414439919865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35634511088023434282820736707289513228929378430589354929580300400354301984576500240584948385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28835192139747678441 : Int) * (409083037699749306124519964574128795783940131356823125333457849553248 : Int) * (35634511088023434282820736707289513228929378430589354929580300400354301984576500240584948385 : Int) = (11795987993183914402099355424930489973948766665111837317878940266187728761610657011126368 : Int) * 17442250474688688675049 * 2042999619787276515493973434417140405103222456420242181759414439919865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH2) = N3.frac (11795987993183914402099355424930489973948766665111837317878940266187728761610657011126368) (35634511088023434282820736707289513228929378430589354929580300400354301984576500240584948385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35634511088023434282820736707289513228929378430589354929580300400354301984576500240584948385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35634511088023434282820736707289513228929378430589354929580300400354301984576500240584948385 + (11795987993183914402099355424930489973948766665111837317878940266187728761610657011126368 : Int) * 3) * (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 : Int) = (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489 : Int) * 3 * 35634511088023434282820736707289513228929378430589354929580300400354301984576500240584948385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH2)) = N3.frac (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489) (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489 : Int) * 106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 = (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489 : Int) * 106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH2)) = q11EdgeS005G000082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 1 4 q11EdgeS005G000082P04LogH2 q11EdgeS005G000082P04LogH1 q11EdgeS005G000082P04LogH2_exact hBridge32
theorem q11EdgeS005G000082P04LogH0_exact : hsum (q11EdgeS005G000082P04LogY ^ 2) 0 6 = q11EdgeS005G000082P04LogH0 := by
  have hBridge1 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge8 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P04LogH0 = N3.frac (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748) (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865) := by simp only [q11EdgeS005G000082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P04LogH1 = N3.frac (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489) (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155) := by simp only [q11EdgeS005G000082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28835192139747678441 : Int) * (35669899052002986026027034773564304698851224730584690441533937221152865170861332211618327489 : Int) * (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) = (342849464256636556458683524341148587548888981677454705630324010676300099374083674967052360258102094051667654883 : Int) * 17442250474688688675049 * 106903533264070302848462210121868539686788135291768064788740901201062905953729500721754845155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH1) = N3.frac (342849464256636556458683524341148587548888981677454705630324010676300099374083674967052360258102094051667654883) (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 + (342849464256636556458683524341148587548888981677454705630324010676300099374083674967052360258102094051667654883 : Int) * 1) * (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) = (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748 : Int) * 1 * 621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH1)) = N3.frac (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748) (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748 : Int) * 621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 = (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748 : Int) * 621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P04LogY ^ 2) * q11EdgeS005G000082P04LogH1)) = q11EdgeS005G000082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 0 5 q11EdgeS005G000082P04LogH1 q11EdgeS005G000082P04LogH0 q11EdgeS005G000082P04LogH1_exact hBridge32
theorem q11EdgeS005G000082P04LogP0_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P04LogP0 := by
  have hBridge1 : q11EdgeS005G000082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P04LogP1_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P04LogP1 := by
  have hBridge1 : q11EdgeS005G000082P04LogP1 = N3.frac (28835192139747678441) (17442250474688688675049) := by simp only [q11EdgeS005G000082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge10 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28835192139747678441 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 1 * 17442250474688688675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogP0 * (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28835192139747678441 : Int) * 17442250474688688675049 = (28835192139747678441 : Int) * 17442250474688688675049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P04LogP0 * (q11EdgeS005G000082P04LogY ^ 2)) = q11EdgeS005G000082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 0 q11EdgeS005G000082P04LogP0 q11EdgeS005G000082P04LogP1 q11EdgeS005G000082P04LogP0_exact hBridge19
theorem q11EdgeS005G000082P04LogP2_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P04LogP2 := by
  have hBridge1 : q11EdgeS005G000082P04LogP2 = N3.frac (831468305736166298330404973649136190481) (304232101621777785414097996537592747115152401) := by simp only [q11EdgeS005G000082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P04LogP1 = N3.frac (28835192139747678441) (17442250474688688675049) := by simp only [q11EdgeS005G000082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge10 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge9.trans hBridge8
  have hInt11 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (304232101621777785414097996537592747115152401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28835192139747678441 : Int) * (28835192139747678441 : Int) * (304232101621777785414097996537592747115152401 : Int) = (831468305736166298330404973649136190481 : Int) * 17442250474688688675049 * 17442250474688688675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogP1 * (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (831468305736166298330404973649136190481) (304232101621777785414097996537592747115152401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (304232101621777785414097996537592747115152401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (304232101621777785414097996537592747115152401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (831468305736166298330404973649136190481 : Int) * 304232101621777785414097996537592747115152401 = (831468305736166298330404973649136190481 : Int) * 304232101621777785414097996537592747115152401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P04LogP1 * (q11EdgeS005G000082P04LogY ^ 2)) = q11EdgeS005G000082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 1 q11EdgeS005G000082P04LogP1 q11EdgeS005G000082P04LogP2 q11EdgeS005G000082P04LogP1_exact hBridge19
theorem q11EdgeS005G000082P04LogP3_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P04LogP3 := by
  have hBridge1 : q11EdgeS005G000082P04LogP3 = N3.frac (23975548354012821980187350496106492117494770056754513120121) (5306492518927990949334995933551014039229149237455174498076401142649) := by simp only [q11EdgeS005G000082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P04LogP2 = N3.frac (831468305736166298330404973649136190481) (304232101621777785414097996537592747115152401) := by simp only [q11EdgeS005G000082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge10 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge9.trans hBridge8
  have hInt11 : (304232101621777785414097996537592747115152401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5306492518927990949334995933551014039229149237455174498076401142649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (831468305736166298330404973649136190481 : Int) * (28835192139747678441 : Int) * (5306492518927990949334995933551014039229149237455174498076401142649 : Int) = (23975548354012821980187350496106492117494770056754513120121 : Int) * 304232101621777785414097996537592747115152401 * 17442250474688688675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogP2 * (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (23975548354012821980187350496106492117494770056754513120121) (5306492518927990949334995933551014039229149237455174498076401142649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5306492518927990949334995933551014039229149237455174498076401142649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5306492518927990949334995933551014039229149237455174498076401142649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23975548354012821980187350496106492117494770056754513120121 : Int) * 5306492518927990949334995933551014039229149237455174498076401142649 = (23975548354012821980187350496106492117494770056754513120121 : Int) * 5306492518927990949334995933551014039229149237455174498076401142649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P04LogP2 * (q11EdgeS005G000082P04LogY ^ 2)) = q11EdgeS005G000082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 2 q11EdgeS005G000082P04LogP2 q11EdgeS005G000082P04LogP3 q11EdgeS005G000082P04LogP2_exact hBridge19
theorem q11EdgeS005G000082P04LogP4_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P04LogP4 := by
  have hBridge1 : q11EdgeS005G000082P04LogP4 = N3.frac (691339543443770914083753125604724682720100136510527599075773117818185115011361) (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801) := by simp only [q11EdgeS005G000082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P04LogP3 = N3.frac (23975548354012821980187350496106492117494770056754513120121) (5306492518927990949334995933551014039229149237455174498076401142649) := by simp only [q11EdgeS005G000082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge10 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge9.trans hBridge8
  have hInt11 : (5306492518927990949334995933551014039229149237455174498076401142649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23975548354012821980187350496106492117494770056754513120121 : Int) * (28835192139747678441 : Int) * (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 : Int) = (691339543443770914083753125604724682720100136510527599075773117818185115011361 : Int) * 5306492518927990949334995933551014039229149237455174498076401142649 * 17442250474688688675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogP3 * (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (691339543443770914083753125604724682720100136510527599075773117818185115011361) (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (691339543443770914083753125604724682720100136510527599075773117818185115011361 : Int) * 92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 = (691339543443770914083753125604724682720100136510527599075773117818185115011361 : Int) * 92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P04LogP3 * (q11EdgeS005G000082P04LogY ^ 2)) = q11EdgeS005G000082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 3 q11EdgeS005G000082P04LogP3 q11EdgeS005G000082P04LogP4 q11EdgeS005G000082P04LogP3_exact hBridge19
theorem q11EdgeS005G000082P04LogP5_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P04LogP5 := by
  have hBridge1 : q11EdgeS005G000082P04LogP5 = N3.frac (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201) (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249) := by simp only [q11EdgeS005G000082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P04LogP4 = N3.frac (691339543443770914083753125604724682720100136510527599075773117818185115011361) (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801) := by simp only [q11EdgeS005G000082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge10 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge9.trans hBridge8
  have hInt11 : (92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (691339543443770914083753125604724682720100136510527599075773117818185115011361 : Int) * (28835192139747678441 : Int) * (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 : Int) = (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201 : Int) * 92557171657203725409923991447505229166050333585946376440468312728192992167731169456064801 * 17442250474688688675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogP4 * (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201) (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201 : Int) * 1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 = (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201 : Int) * 1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P04LogP4 * (q11EdgeS005G000082P04LogY ^ 2)) = q11EdgeS005G000082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 4 q11EdgeS005G000082P04LogP4 q11EdgeS005G000082P04LogP5 q11EdgeS005G000082P04LogP4_exact hBridge19
theorem q11EdgeS005G000082P04LogP6_exact : (q11EdgeS005G000082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P04LogP6 := by
  have hBridge1 : q11EdgeS005G000082P04LogP6 = N3.frac (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641) (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201) := by simp only [q11EdgeS005G000082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P04LogP5 = N3.frac (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201) (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249) := by simp only [q11EdgeS005G000082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge10 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge9.trans hBridge8
  have hInt11 : (1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19934908569006571722348372923257322272810918326611576425042355127622899345222417571132279089768201 : Int) * (28835192139747678441 : Int) * (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 : Int) = (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641 : Int) * 1614405371273704120960695073398047397604800039608197619657090735422853161918935092193582210882082239818175850249 * 17442250474688688675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P04LogP5 * (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641) (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641 : Int) * 28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 = (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641 : Int) * 28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P04LogP5 * (q11EdgeS005G000082P04LogY ^ 2)) = q11EdgeS005G000082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04LogY ^ 2) 5 q11EdgeS005G000082P04LogP5 q11EdgeS005G000082P04LogP6 q11EdgeS005G000082P04LogP5_exact hBridge19
def q11EdgeS005G000082P04LogPositive : QI := ⟨((672663263693 : Rat) / 1099511627776), ((672663263695 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082P04LogPositive_exact : logPos q11EdgeS005G000082P04LogArgument q11EdgeS005G000082P04LogK = q11EdgeS005G000082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P04LogArgument q11EdgeS005G000082P04LogK q11EdgeS005G000082P04LogDown q11EdgeS005G000082P04LogUp q11EdgeS005G000082P04LogY q11EdgeS005G000082P04LogH0 q11EdgeS005G000082P04LogP6 q11EdgeS005G000082P04LogPositive
    q11EdgeS005G000082P04LogDown_exact q11EdgeS005G000082P04LogUp_exact q11EdgeS005G000082P04LogY_exact q11EdgeS005G000082P04LogH0_exact q11EdgeS005G000082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P04LogDown = N3.frac (63349635757) (68719476736) := by simp only [q11EdgeS005G000082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P04LogUp = N3.frac (1013594172113) (1099511627776) := by simp only [q11EdgeS005G000082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P04LogY = N3.frac (-5369840979) (132069112493) := by simp only [q11EdgeS005G000082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P04LogH0 = N3.frac (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748) (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865) := by simp only [q11EdgeS005G000082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P04LogP6 = N3.frac (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641) (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201) := by simp only [q11EdgeS005G000082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (63349635757 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (132069112493 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-5369840979 : Int) * 1 < (0 : Int) * 132069112493 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082P04LogY) = N3.frac (5369840979) (132069112493) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5369840979) (132069112493))
  have hInt18 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-5369840979 : Int) * (621888917404632723126326286782589396665396904230833538273610257148474767438164094169496203549859764424049370000748 : Int) * (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) = (-3339444593065343121088107888490054605944734247638468409149197273110607493536948401397775685606962232707546640149149871052292 : Int) * 132069112493 * 621546067940376086569867603258248248077848015249156083567979933137798467338790010494529151189601662329997702345865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0) = N3.frac (-3339444593065343121088107888490054605944734247638468409149197273110607493536948401397775685606962232707546640149149871052292) (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3339444593065343121088107888490054605944734247638468409149197273110607493536948401397775685606962232707546640149149871052292 : Int) * (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) = (-6678889186130686242176215776980109211889468495276936818298394546221214987073896802795551371213924465415093280298299742104584 : Int) * 1 * 82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) = N3.frac (-6678889186130686242176215776980109211889468495276936818298394546221214987073896802795551371213924465415093280298299742104584) (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3718916025865759183204014654092173057758980518250041660312721303611958827256167262080621351744578428346874627094203090147604322073916146876952093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5369840979 : Int) * (574826918875606937327951868000270105801294652923651007139998313592106190396535147772024785306273293841986726575054641 : Int) * (3718916025865759183204014654092173057758980518250041660312721303611958827256167262080621351744578428346874627094203090147604322073916146876952093 : Int) = (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * 132069112493 * 28158862853438734383696913195945429330651393023971455941149914937150866610209282116225974688503795701408996725135607065002072846737201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) = N3.frac (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539) (3718916025865759183204014654092173057758980518250041660312721303611958827256167262080621351744578428346874627094203090147604322073916146876952093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (132069112493 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5369840979 : Int) * (-5369840979 : Int) * (17442250474688688675049 : Int) = (28835192139747678441 : Int) * 132069112493 * 132069112493 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) = N3.frac (28835192139747678441) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082P04LogY ^ 2) = (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogY) := pow_two q11EdgeS005G000082P04LogY
  have hBridge39 : (q11EdgeS005G000082P04LogY ^ 2) = N3.frac (28835192139747678441) (17442250474688688675049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 17442250474688688675049 - (28835192139747678441 : Int) * 1) * (17442250474688688675049 : Int) = (17413415282548940996608 : Int) * 1 * 17442250474688688675049 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2)) = N3.frac (17413415282548940996608) (17442250474688688675049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3718916025865759183204014654092173057758980518250041660312721303611958827256167262080621351744578428346874627094203090147604322073916146876952093 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (17442250474688688675049 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3712767985604954479459805643436719689061805321688639276027787997820134386514006547349183463543868274726021698688773777676358864764799986754912256 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (17413415282548940996608 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * 17442250474688688675049 * (3712767985604954479459805643436719689061805321688639276027787997820134386514006547349183463543868274726021698688773777676358864764799986754912256 : Int) = (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * 3718916025865759183204014654092173057758980518250041660312721303611958827256167262080621351744578428346874627094203090147604322073916146876952093 * (17413415282548940996608 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))) = N3.frac (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539) (3712767985604954479459805643436719689061805321688639276027787997820134386514006547349183463543868274726021698688773777676358864764799986754912256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3712767985604954479459805643436719689061805321688639276027787997820134386514006547349183463543868274726021698688773777676358864764799986754912256 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * (1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 : Int) = (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * 1 * 3712767985604954479459805643436719689061805321688639276027787997820134386514006547349183463543868274726021698688773777676358864764799986754912256 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2)))) = N3.frac (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539) (1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G000082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G000082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1013594172113 : Int) * 68719476736 - (63349635757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082P04LogUp - q11EdgeS005G000082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1013594172112 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (63349635757 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (1013594172112 : Int) = (1 : Int) * 1099511627776 * (63349635757 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P04LogUp - q11EdgeS005G000082P04LogDown) / q11EdgeS005G000082P04LogDown) = N3.frac (1) (1013594172112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6678889186130686242176215776980109211889468495276936818298394546221214987073896802795551371213924465415093280298299742104584 : Int) * 1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 - (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * 82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445) * (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) = (-58151135512109476360754441584512005136580751130008062268397428863970349388193592074611019821583588999933057377108667223449767137572485066447038051 : Int) * 82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 * 1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) = N3.frac (-58151135512109476360754441584512005136580751130008062268397428863970349388193592074611019821583588999933057377108667223449767137572485066447038051) (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-58151135512109476360754441584512005136580751130008062268397428863970349388193592074611019821583588999933057377108667223449767137572485066447038051 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280) * (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 : Int) = (41699083975528347211490524310866354888132106416016881676331007073035259475386028075532148214612570198702455546709754622693167159475827414443618198745844178117901 : Int) * 714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogK : Rat) * L2.lo)) = N3.frac (41699083975528347211490524310866354888132106416016881676331007073035259475386028075532148214612570198702455546709754622693167159475827414443618198745844178117901) (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6678889186130686242176215776980109211889468495276936818298394546221214987073896802795551371213924465415093280298299742104584 : Int) * 1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 + (3086729144810542735560320702927449197200457658523003336434984534317784512110890696120039241941303399046008675136796730405933539 : Int) * 82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445) * (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) = (-58151135512109473983973000080394098755133809875872180424045031801257780333255500649916945496197752987502841082305049958023087282239002653878213021 : Int) * 82087037566399350193922950998829881205513480547297574224054850602342524253329644238506621029527306714120267039547574678391445 * 1856383992802477239729902821718359844530902660844319638013893998910067193257003273674591731771934137363010849344386888838179432382399993377456128 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) = N3.frac (-58151135512109473983973000080394098755133809875872180424045031801257780333255500649916945496197752987502841082305049958023087282239002653878213021) (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1013594172112 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-58151135512109473983973000080394098755133809875872180424045031801257780333255500649916945496197752987502841082305049958023087282239002653878213021 : Int) * 1013594172112 + (1 : Int) * 714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280) * (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) = (-58151135511404351700426582805276998090166240127781689516369481276312884013561046564600670213974351465100269816952834421331800138479384705555847581 : Int) * 714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 * 1013594172112 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogUp - q11EdgeS005G000082P04LogDown) / q11EdgeS005G000082P04LogDown)) = N3.frac (-58151135511404351700426582805276998090166240127781689516369481276312884013561046564600670213974351465100269816952834421331800138479384705555847581) (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-58151135511404351700426582805276998090166240127781689516369481276312884013561046564600670213974351465100269816952834421331800138479384705555847581 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280) * (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 : Int) = (41699083975595593139400620156705279370831550575389968728883453925917885859669846768654127496706875599092842640910654456849463524840921533810634948267788605364979 : Int) * 714707837228953737296012586361568540144397524425063060635349189580375869403946260364717816732194642884759176997588952202699081467223997450320609280 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogUp - q11EdgeS005G000082P04LogDown) / q11EdgeS005G000082P04LogDown)) + ((q11EdgeS005G000082P04LogK : Rat) * L2.hi)) = N3.frac (41699083975595593139400620156705279370831550575389968728883453925917885859669846768654127496706875599092842640910654456849463524840921533810634948267788605364979) (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (672663263693 : Int) * 68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 ≤ (41699083975528347211490524310866354888132106416016881676331007073035259475386028075532148214612570198702455546709754622693167159475827414443618198745844178117901 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (41699083975528347211490524310866354888132106416016881676331007073035259475386028075532148214612570198702455546709754622693167159475827414443618198745844178117901 : Int) * 1099511627776 < ((672663263693 : Int)+1) * 68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogK : Rat) * L2.lo))) = N3.frac (672663263693) 1099511627776 := root129_rdn_cert (672663263693 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((672663263695 : Int)-1) * 68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 < (41699083975595593139400620156705279370831550575389968728883453925917885859669846768654127496706875599092842640910654456849463524840921533810634948267788605364979 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (41699083975595593139400620156705279370831550575389968728883453925917885859669846768654127496706875599092842640910654456849463524840921533810634948267788605364979 : Int) * 1099511627776 ≤ (672663263695 : Int) * 68159850809951184968568094860226491941871406977182680190596503217732989254374147449943334267825569427944104861983199329633625170442962403328000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogUp - q11EdgeS005G000082P04LogDown) / q11EdgeS005G000082P04LogDown)) + ((q11EdgeS005G000082P04LogK : Rat) * L2.hi))) = N3.frac (672663263695) 1099511627776 := root129_rup_cert (672663263695 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082P04LogPositive.lo = N3.frac (672663263693) (1099511627776) := by simp only [q11EdgeS005G000082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082P04LogPositive.hi = N3.frac (672663263695) (1099511627776) := by simp only [q11EdgeS005G000082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (672663263693 : Int) * 1099511627776 = (672663263693 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogK : Rat) * L2.lo))) = q11EdgeS005G000082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (672663263695 : Int) * 1099511627776 = (672663263695 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082P04LogY * q11EdgeS005G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P04LogY) * q11EdgeS005G000082P04LogP6) / ((1 : Rat) - (q11EdgeS005G000082P04LogY ^ 2))))) + ((q11EdgeS005G000082P04LogUp - q11EdgeS005G000082P04LogDown) / q11EdgeS005G000082P04LogDown)) + ((q11EdgeS005G000082P04LogK : Rat) * L2.hi))) = q11EdgeS005G000082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082P04LogValue : QI := ⟨((672663263693 : Rat) / 1099511627776), ((672663263695 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082P04LogValue_exact : logI q11EdgeS005G000082P04LogArgument = q11EdgeS005G000082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P04LogArgument q11EdgeS005G000082P04LogK q11EdgeS005G000082P04LogPositive q11EdgeS005G000082P04LogValue q11EdgeS005G000082P04LogK_exact q11EdgeS005G000082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P04LogArgument = N3.frac (389442667846787581303085246172741856448521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (389442667846787581303085246172741856448521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P04LogPositive.lo = N3.frac (672663263693) (1099511627776) := by simp only [q11EdgeS005G000082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P04LogPositive.hi = N3.frac (672663263695) (1099511627776) := by simp only [q11EdgeS005G000082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P04LogValue.lo = N3.frac (672663263693) (1099511627776) := by simp only [q11EdgeS005G000082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P04LogValue.hi = N3.frac (672663263695) (1099511627776) := by simp only [q11EdgeS005G000082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (672663263693 : Int) * 1099511627776 = (672663263693 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P04LogPositive.lo = q11EdgeS005G000082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (672663263695 : Int) * 1099511627776 = (672663263695 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P04LogPositive.hi = q11EdgeS005G000082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P04AtanMagnitude : Rat := ((385210715856069982211 : Rat) / 490973901787500000000)
def q11EdgeS005G000082P04AtanReduced : Rat := ((385210715856069982211 : Rat) / 490973901787500000000)
def q11EdgeS005G000082P04AtanRatio : Rat := ((67921158061779928844 : Rat) / 3119527754718209946633)
def q11EdgeS005G000082P04AtanDown : Rat := ((23939553975 : Rat) / 1099511627776)
def q11EdgeS005G000082P04AtanUp : Rat := ((2992444247 : Rat) / 137438953472)
def q11EdgeS005G000082P04AtanIndex : Nat := 3
theorem q11EdgeS005G000082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P04AtanArgument = q11EdgeS005G000082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P04AtanArgument = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (385210715856069982211 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P04AtanMagnitude = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (385210715856069982211 : Int) * 490973901787500000000 = (385210715856069982211 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P04AtanArgument = q11EdgeS005G000082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P04AtanMagnitude = q11EdgeS005G000082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P04AtanMagnitude = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (385210715856069982211 : Int) * 1 ≤ (1 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P04AtanReduced = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (385210715856069982211 : Int) * 490973901787500000000 = (385210715856069982211 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P04AtanMagnitude = q11EdgeS005G000082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P04AtanIndex_exact : atIdx q11EdgeS005G000082P04AtanReduced = q11EdgeS005G000082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P04AtanReduced = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 490973901787500000000 ≤ (385210715856069982211 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 490973901787500000000 ≤ (385210715856069982211 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 490973901787500000000 ≤ (385210715856069982211 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082P04AtanIndex]
theorem q11EdgeS005G000082P04AtanRatio_exact : (q11EdgeS005G000082P04AtanReduced - (q11EdgeS005G000082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P04AtanReduced * ((q11EdgeS005G000082P04AtanIndex : Rat) / 4)) = q11EdgeS005G000082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P04AtanReduced = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((385210715856069982211 : Int) * 4 - (3 : Int) * 490973901787500000000) * (490973901787500000000 : Int) = (16980289515444982211 : Int) * 490973901787500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P04AtanReduced - ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (16980289515444982211) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (654631869050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (385210715856069982211 : Int) * (3 : Int) * (654631869050000000000 : Int) = (385210715856069982211 : Int) * 490973901787500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P04AtanReduced * ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (385210715856069982211) (654631869050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (654631869050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (654631869050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 654631869050000000000 + (385210715856069982211 : Int) * 1) * (654631869050000000000 : Int) = (1039842584906069982211 : Int) * 1 * 654631869050000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P04AtanReduced * ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1039842584906069982211) (654631869050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (654631869050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3119527754718209946633 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1039842584906069982211 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (16980289515444982211 : Int) * 654631869050000000000 * (3119527754718209946633 : Int) = (67921158061779928844 : Int) * 490973901787500000000 * (1039842584906069982211 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P04AtanReduced - ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P04AtanReduced * ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67921158061779928844) (3119527754718209946633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P04AtanRatio = N3.frac (67921158061779928844) (3119527754718209946633) := by simp only [q11EdgeS005G000082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3119527754718209946633 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3119527754718209946633 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (67921158061779928844 : Int) * 3119527754718209946633 = (67921158061779928844 : Int) * 3119527754718209946633 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P04AtanReduced - ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P04AtanReduced * ((q11EdgeS005G000082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P04AtanDown_exact : rdn q11EdgeS005G000082P04AtanRatio = q11EdgeS005G000082P04AtanDown := by
  have hBridge1 : q11EdgeS005G000082P04AtanRatio = N3.frac (67921158061779928844) (3119527754718209946633) := by simp only [q11EdgeS005G000082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3119527754718209946633 : Nat) := by decide +kernel
  have hInt3 : (23939553975 : Int) * 3119527754718209946633 ≤ (67921158061779928844 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (67921158061779928844 : Int) * 1099511627776 < ((23939553975 : Int)+1) * 3119527754718209946633 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P04AtanRatio) = N3.frac (23939553975) 1099511627776 := root129_rdn_cert (23939553975 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23939553975 : Int) * 1099511627776 = (23939553975 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P04AtanRatio) = q11EdgeS005G000082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P04AtanUp_exact : rup q11EdgeS005G000082P04AtanRatio = q11EdgeS005G000082P04AtanUp := by
  have hBridge1 : q11EdgeS005G000082P04AtanRatio = N3.frac (67921158061779928844) (3119527754718209946633) := by simp only [q11EdgeS005G000082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3119527754718209946633 : Nat) := by decide +kernel
  have hInt3 : ((23939553976 : Int)-1) * 3119527754718209946633 < (67921158061779928844 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (67921158061779928844 : Int) * 1099511627776 ≤ (23939553976 : Int) * 3119527754718209946633 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P04AtanRatio) = N3.frac (23939553976) 1099511627776 := root129_rup_cert (23939553976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P04AtanUp = N3.frac (2992444247) (137438953472) := by simp only [q11EdgeS005G000082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23939553976 : Int) * 137438953472 = (2992444247 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P04AtanRatio) = q11EdgeS005G000082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P04AtanH0 : Rat := ((198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G000082P04AtanH1 : Rat := ((164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G000082P04AtanH2 : Rat := ((136001173524214362877444318278715281847583528168694020409210998986940500877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G000082P04AtanH3 : Rat := ((16070592694901823229825390423876199537671477227111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G000082P04AtanH4 : Rat := ((13293026095560223477062311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G000082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P04AtanP1 : Rat := ((573102244521938300625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G000082P04AtanP2 : Rat := ((328446182676083558907887794659312875390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G000082P04AtanP3 : Rat := ((188233244496326055174340051986348460837120277074065195556640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G000082P04AtanP4 : Rat := ((107876894914491251729624650306057995111328620637459440110576306718353808746337890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G000082P04AtanP5 : Rat := ((61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G000082P04AtanP6 : Rat := ((35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G000082P04AtanH6_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 6 0 = q11EdgeS005G000082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P04AtanH5_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 5 1 = q11EdgeS005G000082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-573102244521938300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH6)) = q11EdgeS005G000082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P04AtanDown ^ 2) 5 0 q11EdgeS005G000082P04AtanH6 q11EdgeS005G000082P04AtanH5 q11EdgeS005G000082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0196587eac2c517d : q11EdgeS005G000082P04AtanH4 = N3.frac (13293026095560223477062311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanH4_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 4 2 = q11EdgeS005G000082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH4 = N3.frac (13293026095560223477062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0196587eac2c517d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-573102244521938300625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-573102244521938300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH5) = N3.frac (-573102244521938300625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-573102244521938300625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293026095560223477062311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH5)) = N3.frac (13293026095560223477062311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293026095560223477062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293026095560223477062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH5)) = q11EdgeS005G000082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P04AtanDown ^ 2) 4 1 q11EdgeS005G000082P04AtanH5 q11EdgeS005G000082P04AtanH4 q11EdgeS005G000082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b615a0f1be3fb520 : q11EdgeS005G000082P04AtanH3 = N3.frac (16070592694901823229825390423876199537671477227111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanH3_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 3 3 = q11EdgeS005G000082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH3 = N3.frac (16070592694901823229825390423876199537671477227111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b615a0f1be3fb520
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P04AtanH4 = N3.frac (13293026095560223477062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0196587eac2c517d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-573102244521938300625 : Int) * (13293026095560223477062311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-846473676872695773591819428987668363397249375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH4) = N3.frac (-846473676872695773591819428987668363397249375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-846473676872695773591819428987668363397249375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070592694901823229825390423876199537671477227111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH4)) = N3.frac (16070592694901823229825390423876199537671477227111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070592694901823229825390423876199537671477227111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070592694901823229825390423876199537671477227111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH4)) = q11EdgeS005G000082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P04AtanDown ^ 2) 3 2 q11EdgeS005G000082P04AtanH4 q11EdgeS005G000082P04AtanH3 q11EdgeS005G000082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdd9c0d3e3f1cee7 : q11EdgeS005G000082P04AtanH2 = N3.frac (136001173524214362877444318278715281847583528168694020409210998986940500877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanH2_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 2 4 = q11EdgeS005G000082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH2 = N3.frac (136001173524214362877444318278715281847583528168694020409210998986940500877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdd9c0d3e3f1cee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P04AtanH3 = N3.frac (16070592694901823229825390423876199537671477227111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b615a0f1be3fb520
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-573102244521938300625 : Int) * (16070592694901823229825390423876199537671477227111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9210092744246100093917855697888774226546378145727873230535702518244375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH3) = N3.frac (-9210092744246100093917855697888774226546378145727873230535702518244375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9210092744246100093917855697888774226546378145727873230535702518244375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136001173524214362877444318278715281847583528168694020409210998986940500877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH3)) = N3.frac (136001173524214362877444318278715281847583528168694020409210998986940500877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136001173524214362877444318278715281847583528168694020409210998986940500877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136001173524214362877444318278715281847583528168694020409210998986940500877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH3)) = q11EdgeS005G000082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P04AtanDown ^ 2) 2 3 q11EdgeS005G000082P04AtanH3 q11EdgeS005G000082P04AtanH2 q11EdgeS005G000082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a92258094fdb17c9 : q11EdgeS005G000082P04AtanH1 = N3.frac (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanH1_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 1 5 = q11EdgeS005G000082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH1 = N3.frac (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a92258094fdb17c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P04AtanH2 = N3.frac (136001173524214362877444318278715281847583528168694020409210998986940500877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdd9c0d3e3f1cee7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-573102244521938300625 : Int) * (136001173524214362877444318278715281847583528168694020409210998986940500877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-15588515560868972218865564527810463617879373057332282120202119425375996731078997916745540429625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH2) = N3.frac (-15588515560868972218865564527810463617879373057332282120202119425375996731078997916745540429625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-15588515560868972218865564527810463617879373057332282120202119425375996731078997916745540429625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH2)) = N3.frac (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH2)) = q11EdgeS005G000082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P04AtanDown ^ 2) 1 4 q11EdgeS005G000082P04AtanH2 q11EdgeS005G000082P04AtanH1 q11EdgeS005G000082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fa8d838de7e311f : q11EdgeS005G000082P04AtanH0 = N3.frac (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanH0_exact : hsum (-q11EdgeS005G000082P04AtanDown ^ 2) 0 6 = q11EdgeS005G000082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge8 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (-573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P04AtanH0 = N3.frac (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fa8d838de7e311f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P04AtanH1 = N3.frac (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a92258094fdb17c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-573102244521938300625 : Int) * (164424236219227469427760074681472081433554610102290266439561597444034790894916085358017844072827477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-31410632943681548369772618345667823224130503434326242761931493652448084171965679671148431457973601582452063361395424375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH1) = N3.frac (-31410632943681548369772618345667823224130503434326242761931493652448084171965679671148431457973601582452063361395424375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-31410632943681548369772618345667823224130503434326242761931493652448084171965679671148431457973601582452063361395424375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH1)) = N3.frac (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P04AtanDown ^ 2)) * q11EdgeS005G000082P04AtanH1)) = q11EdgeS005G000082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P04AtanDown ^ 2) 0 5 q11EdgeS005G000082P04AtanH1 q11EdgeS005G000082P04AtanH0 q11EdgeS005G000082P04AtanH1_exact hBridge33
theorem q11EdgeS005G000082P04AtanP0_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee30db89c80b5706 : q11EdgeS005G000082P04AtanP1 = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanP1_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP1 = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee30db89c80b5706
  have hBridge2 : q11EdgeS005G000082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge10 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (573102244521938300625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P04AtanP0 * (q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573102244521938300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (573102244521938300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P04AtanP0 * (q11EdgeS005G000082P04AtanDown ^ 2)) = q11EdgeS005G000082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04AtanDown ^ 2) 0 q11EdgeS005G000082P04AtanP0 q11EdgeS005G000082P04AtanP1 q11EdgeS005G000082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4a7b81ab5a9d7e6 : q11EdgeS005G000082P04AtanP2 = N3.frac (328446182676083558907887794659312875390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanP2_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP2 = N3.frac (328446182676083558907887794659312875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4a7b81ab5a9d7e6
  have hBridge2 : q11EdgeS005G000082P04AtanP1 = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee30db89c80b5706
  have hBridge3 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge10 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573102244521938300625 : Int) * (573102244521938300625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (328446182676083558907887794659312875390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P04AtanP1 * (q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (328446182676083558907887794659312875390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328446182676083558907887794659312875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (328446182676083558907887794659312875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P04AtanP1 * (q11EdgeS005G000082P04AtanDown ^ 2)) = q11EdgeS005G000082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04AtanDown ^ 2) 1 q11EdgeS005G000082P04AtanP1 q11EdgeS005G000082P04AtanP2 q11EdgeS005G000082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb4f3f119fb287a4 : q11EdgeS005G000082P04AtanP3 = N3.frac (188233244496326055174340051986348460837120277074065195556640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanP3_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP3 = N3.frac (188233244496326055174340051986348460837120277074065195556640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb4f3f119fb287a4
  have hBridge2 : q11EdgeS005G000082P04AtanP2 = N3.frac (328446182676083558907887794659312875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4a7b81ab5a9d7e6
  have hBridge3 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge10 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328446182676083558907887794659312875390625 : Int) * (573102244521938300625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (188233244496326055174340051986348460837120277074065195556640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P04AtanP2 * (q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (188233244496326055174340051986348460837120277074065195556640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188233244496326055174340051986348460837120277074065195556640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (188233244496326055174340051986348460837120277074065195556640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P04AtanP2 * (q11EdgeS005G000082P04AtanDown ^ 2)) = q11EdgeS005G000082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04AtanDown ^ 2) 2 q11EdgeS005G000082P04AtanP2 q11EdgeS005G000082P04AtanP3 q11EdgeS005G000082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_305a649323b434c5 : q11EdgeS005G000082P04AtanP4 = N3.frac (107876894914491251729624650306057995111328620637459440110576306718353808746337890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanP4_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP4 = N3.frac (107876894914491251729624650306057995111328620637459440110576306718353808746337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_305a649323b434c5
  have hBridge2 : q11EdgeS005G000082P04AtanP3 = N3.frac (188233244496326055174340051986348460837120277074065195556640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb4f3f119fb287a4
  have hBridge3 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge10 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188233244496326055174340051986348460837120277074065195556640625 : Int) * (573102244521938300625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (107876894914491251729624650306057995111328620637459440110576306718353808746337890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P04AtanP3 * (q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (107876894914491251729624650306057995111328620637459440110576306718353808746337890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107876894914491251729624650306057995111328620637459440110576306718353808746337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (107876894914491251729624650306057995111328620637459440110576306718353808746337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P04AtanP3 * (q11EdgeS005G000082P04AtanDown ^ 2)) = q11EdgeS005G000082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04AtanDown ^ 2) 3 q11EdgeS005G000082P04AtanP3 q11EdgeS005G000082P04AtanP4 q11EdgeS005G000082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd3ae49358901531 : q11EdgeS005G000082P04AtanP5 = N3.frac (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanP5_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP5 = N3.frac (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd3ae49358901531
  have hBridge2 : q11EdgeS005G000082P04AtanP4 = N3.frac (107876894914491251729624650306057995111328620637459440110576306718353808746337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_305a649323b434c5
  have hBridge3 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge10 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107876894914491251729624650306057995111328620637459440110576306718353808746337890625 : Int) * (573102244521938300625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P04AtanP4 * (q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P04AtanP4 * (q11EdgeS005G000082P04AtanDown ^ 2)) = q11EdgeS005G000082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04AtanDown ^ 2) 4 q11EdgeS005G000082P04AtanP4 q11EdgeS005G000082P04AtanP5 q11EdgeS005G000082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4116d6a024809a7 : q11EdgeS005G000082P04AtanP6 = N3.frac (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanP6_exact : (q11EdgeS005G000082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P04AtanP6 = N3.frac (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4116d6a024809a7
  have hBridge2 : q11EdgeS005G000082P04AtanP5 = N3.frac (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd3ae49358901531
  have hBridge3 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23939553975 : Int) * (23939553975 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (573102244521938300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P04AtanDown ^ 2) = (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanDown) := pow_two q11EdgeS005G000082P04AtanDown
  have hBridge10 : (q11EdgeS005G000082P04AtanDown ^ 2) = N3.frac (573102244521938300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61824490607552207692988036982306505742297258419854133527795773902199003396439429333973922824859619140625 : Int) * (573102244521938300625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P04AtanP5 * (q11EdgeS005G000082P04AtanDown ^ 2)) = N3.frac (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P04AtanP5 * (q11EdgeS005G000082P04AtanDown ^ 2)) = q11EdgeS005G000082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P04AtanDown ^ 2) 5 q11EdgeS005G000082P04AtanP5 q11EdgeS005G000082P04AtanP6 q11EdgeS005G000082P04AtanP5_exact hBridge19
def q11EdgeS005G000082P04AtanSeries : QI := ⟨((74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725 : Rat) / (1001 * 2 ^ 520)), ((74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G000082P04AtanShifted : QI := ⟨((1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G000082P04AtanPositive : QI := ⟨((1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G000082P04AtanValue : QI := ⟨((365736361867 : Rat) / 549755813888), ((91434090467 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6a30076ed0e66454 : q11EdgeS005G000082P04AtanSeries.lo = N3.frac (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1578675f82cf2186 : q11EdgeS005G000082P04AtanSeries.hi = N3.frac (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanSeries_exact : atser q11EdgeS005G000082P04AtanRatio = q11EdgeS005G000082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P04AtanRatio q11EdgeS005G000082P04AtanDown q11EdgeS005G000082P04AtanUp q11EdgeS005G000082P04AtanH0 q11EdgeS005G000082P04AtanP6 q11EdgeS005G000082P04AtanSeries
    q11EdgeS005G000082P04AtanDown_exact q11EdgeS005G000082P04AtanUp_exact q11EdgeS005G000082P04AtanH0_exact q11EdgeS005G000082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P04AtanDown = N3.frac (23939553975) (1099511627776) := by simp only [q11EdgeS005G000082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P04AtanUp = N3.frac (2992444247) (137438953472) := by simp only [q11EdgeS005G000082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P04AtanH0 = N3.frac (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fa8d838de7e311f
  have hBridge7 : q11EdgeS005G000082P04AtanP6 = N3.frac (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4116d6a024809a7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23939553975 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (23939553975 : Int) * (198801829979748279855136003625886246500163215544415884245198838959977418811124806306811543771112639418982092178540161565577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (4759227139128957102505433539767699505300812144835103070735289739889712282410102631043335362261626077175434435266587534504351093518575 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanH0) = N3.frac (4759227139128957102505433539767699505300812144835103070735289739889712282410102631043335362261626077175434435266587534504351093518575) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23939553975 : Int) * (35431754333613663140717580133960074487709155315482733320710533610946447813633531344686079530728991571749668180942535400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) = N3.frac (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) / (13 : Rat)) = N3.frac (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4759227139128957102505433539767699505300812144835103070735289739889712282410102631043335362261626077175434435266587534504351093518575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanH0) - ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) / (13 : Rat))) = N3.frac (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4759227139128957102505433539767699505300812144835103070735289739889712282410102631043335362261626077175434435266587534504351093518575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (848220395298484445554676529848324933693533797776657047511680804730304138269000664495966730357029364829221266606013892590999603271484375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (74796183408747596386881397071362959479216065563706470644027541244314468541851788266062317185242258917629751301990121398696558100439024326531552837859006146475 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanH0) + ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) / (13 : Rat))) = N3.frac (74796183408747596386881397071362959479216065563706470644027541244314468541851788266062317185242258917629751301990121398696558100439024326531552837859006146475) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2992444247 : Int) * 1099511627776 - (23939553975 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P04AtanUp - q11EdgeS005G000082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((74796183408747596386881397071362959479216065563706470644027541244314468541851788266062317185242258917629751301990121398696558100439024326531552837859006146475 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanH0) + ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P04AtanUp - q11EdgeS005G000082P04AtanDown)) = N3.frac (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P04AtanSeries.lo = N3.frac (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a30076ed0e66454
  have hBridge52 : q11EdgeS005G000082P04AtanSeries.hi = N3.frac (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1578675f82cf2186
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanH0) - ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) / (13 : Rat))) = q11EdgeS005G000082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanH0) + ((q11EdgeS005G000082P04AtanDown * q11EdgeS005G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P04AtanUp - q11EdgeS005G000082P04AtanDown)) = q11EdgeS005G000082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c3218c4b38fae52 : q11EdgeS005G000082P04AtanShifted.lo = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_048b44cf1d7d95d7 : q11EdgeS005G000082P04AtanShifted.hi = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanShifted_exact : atanS q11EdgeS005G000082P04AtanReduced = q11EdgeS005G000082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P04AtanReduced q11EdgeS005G000082P04AtanRatio q11EdgeS005G000082P04AtanIndex q11EdgeS005G000082P04AtanSeries q11EdgeS005G000082P04AtanShifted
    q11EdgeS005G000082P04AtanIndex_exact q11EdgeS005G000082P04AtanRatio_exact q11EdgeS005G000082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P04AtanSeries.lo = N3.frac (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a30076ed0e66454
  have hBridge9 : q11EdgeS005G000082P04AtanSeries.hi = N3.frac (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1578675f82cf2186
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (74796183408747596386750771130486992874600645378109828604238737039456863356534989422133850347948832815297372425515138876512858025381698187072538898955197552725 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082P04AtanSeries.lo) = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (74796183411872466685747705294975938306239025035760817384835177366324484658436785376620902570982685326796306765121108156749086129957367750186520411450602612651 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082P04AtanSeries.hi) = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P04AtanShifted.lo = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c3218c4b38fae52
  have hBridge21 : q11EdgeS005G000082P04AtanShifted.hi = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_048b44cf1d7d95d7
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082P04AtanSeries.lo) = q11EdgeS005G000082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082P04AtanSeries.hi) = q11EdgeS005G000082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8ba35a1dcf8bc4a9 : q11EdgeS005G000082P04AtanPositive.lo = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_256e05f6268b622a : q11EdgeS005G000082P04AtanPositive.hi = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P04AtanPositive_exact : atanP q11EdgeS005G000082P04AtanMagnitude = q11EdgeS005G000082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P04AtanMagnitude q11EdgeS005G000082P04AtanReduced q11EdgeS005G000082P04AtanShifted q11EdgeS005G000082P04AtanPositive
    q11EdgeS005G000082P04AtanReduced_exact q11EdgeS005G000082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P04AtanMagnitude = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (385210715856069982211 : Int) * 1 ≤ (1 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P04AtanShifted.lo = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c3218c4b38fae52
  have hBridge10 : q11EdgeS005G000082P04AtanShifted.hi = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_048b44cf1d7d95d7
  have hBridge11 : q11EdgeS005G000082P04AtanPositive.lo = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ba35a1dcf8bc4a9
  have hBridge12 : q11EdgeS005G000082P04AtanPositive.hi = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_256e05f6268b622a
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082P04AtanShifted.lo = q11EdgeS005G000082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082P04AtanShifted.hi = q11EdgeS005G000082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082P04AtanValue_exact : atanI q11EdgeS005G000082P04AtanArgument = q11EdgeS005G000082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P04AtanArgument q11EdgeS005G000082P04AtanMagnitude q11EdgeS005G000082P04AtanPositive q11EdgeS005G000082P04AtanValue
    q11EdgeS005G000082P04AtanMagnitude_exact q11EdgeS005G000082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P04AtanArgument = N3.frac (385210715856069982211) (490973901787500000000) := by simp only [q11EdgeS005G000082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (385210715856069982211 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P04AtanPositive.lo = N3.frac (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ba35a1dcf8bc4a9
  have hBridge10 : q11EdgeS005G000082P04AtanPositive.hi = N3.frac (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_256e05f6268b622a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (731472723734 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1202765350143120150196025846580739679281872668081160976166580528072230241450423307017214368583047414107222294593078271849250543736868498155932658514913134150197710005706162176 rfl
  have hInt13 : (1089934057631259527920502893898694952549664666022205624903636431514427271961345736938874688858644551390895750744786934454458591065093653071018907743394728543681258203059949401 : Int) * 1099511627776 < ((731472723734 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 435566649108898855745575596681473696402556675963392950969806801659884723650116307701862312626067616546796490812765543690862693164347141067258269543569553849802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P04AtanPositive.lo) = N3.frac (731472723734) 1099511627776 := root129_rdn_cert (731472723734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((731472723736 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1202765352012970846821100457458688716025432066129380281291052055365146605009771095508973896198429561212535830386554349418567717148888587884552576110392143628616121613302104063 rfl
  have hInt17 : (1089934057632749582195268273515138737069807612745948694593310710104910625413696222223589109456829317857792892887920587754268220938573069790723326434786322114464011814223900839 : Int) * 1099511627776 ≤ (731472723736 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 435566647239048159120500985803524659658997277915173645845335274366968360090768519210102785010685469441482955019289466121545519752327051338638351948090544371383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS005G000082P04AtanPositive.hi) = N3.frac (731472723736) 1099511627776 := root129_rup_cert (731472723736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P04AtanValue.lo = N3.frac (365736361867) (549755813888) := by simp only [q11EdgeS005G000082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P04AtanValue.hi = N3.frac (91434090467) (137438953472) := by simp only [q11EdgeS005G000082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (731472723734 : Int) * 549755813888 = (365736361867 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P04AtanPositive.lo) = q11EdgeS005G000082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (731472723736 : Int) * 137438953472 = (91434090467 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P04AtanPositive.hi) = q11EdgeS005G000082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P04 : EV := ⟨⟨((8859567205 : Rat) / 68719476736), ((35438268821 : Rat) / 274877906944)⟩, ⟨((672663263693 : Rat) / 2199023255552), ((672663263695 : Rat) / 2199023255552)⟩, ⟨((365736361867 : Rat) / 549755813888), ((91434090467 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G000082P04AtU_exact : edge q11EdgeS005G000082P04U q11EdgeS005G000082Y = q11EdgeS005G000082P04 := by
  refine q11Edge082_exact q11EdgeS005G000082P04U q11EdgeS005G000082Y q11EdgeS005G000082P04LogArgument q11EdgeS005G000082P04AtanArgument q11EdgeS005G000082P04LogValue q11EdgeS005G000082P04AtanValue q11EdgeS005G000082P04
    q11EdgeS005G000082P04LogArgument_exact q11EdgeS005G000082P04AtanArgument_exact q11EdgeS005G000082P04LogValue_exact q11EdgeS005G000082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P04U = N3.frac (385210715856069982211) (459594294761086445000) := by simp only [q11EdgeS005G000082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (385210715856069982211 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P04LogValue.lo = N3.frac (672663263693) (1099511627776) := by simp only [q11EdgeS005G000082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P04LogValue.hi = N3.frac (672663263695) (1099511627776) := by simp only [q11EdgeS005G000082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (672663263693 : Int) * (2199023255552 : Int) = (672663263693 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) = N3.frac (672663263693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (672663263695 : Int) * (2199023255552 : Int) = (672663263695 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) = N3.frac (672663263695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P04AtanValue.lo = N3.frac (365736361867) (549755813888) := by simp only [q11EdgeS005G000082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P04AtanValue.hi = N3.frac (91434090467) (137438953472) := by simp only [q11EdgeS005G000082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((672663263693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1526359991859 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1526359991859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (385210715856069982211 : Int) * (-1526359991859 : Int) * (1010658542298649812328398192640000 : Int) = (-587970225118070540263316234820249 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) - (1 : Rat))) = N3.frac (-587970225118070540263316234820249) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (365736361867 : Int) * (1579153972341640331763122176 : Int) = (1122293803821287613357890625 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.lo) = N3.frac (1122293803821287613357890625) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-587970225118070540263316234820249 : Int) * 1579153972341640331763122176 + (1122293803821287613357890625 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (130297809327553532285733765179751 : Int) * 1010658542298649812328398192640000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.lo)) = N3.frac (130297809327553532285733765179751) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((672663263695 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1526359991857 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1526359991857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (385210715856069982211 : Int) * (-1526359991857 : Int) * (1010658542298649812328398192640000 : Int) = (-587970225117300118831604094855827 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) - (1 : Rat))) = N3.frac (-587970225117300118831604094855827) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (91434090467 : Int) * (394788493085410082940780544 : Int) = (280573450956089050061015625 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.hi) = N3.frac (280573450956089050061015625) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-587970225117300118831604094855827 : Int) * 394788493085410082940780544 + (280573450956089050061015625 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (130297809330287849324595905144173 : Int) * 1010658542298649812328398192640000 * 394788493085410082940780544 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.hi)) = N3.frac (130297809330287849324595905144173) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt79 : (141753075280 : Int) * 1010658542298649812328398192640000 ≤ (130297809327553532285733765179751 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (130297809327553532285733765179751 : Int) * 1099511627776 < ((141753075280 : Int)+1) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.lo))) = N3.frac (141753075280) 1099511627776 := root129_rdn_cert (141753075280 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt83 : ((141753075284 : Int)-1) * 1010658542298649812328398192640000 < (130297809330287849324595905144173 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (130297809330287849324595905144173 : Int) * 1099511627776 ≤ (141753075284 : Int) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.hi))) = N3.frac (141753075284) 1099511627776 := root129_rup_cert (141753075284 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P04.g.lo = N3.frac (8859567205) (68719476736) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (141753075280 : Int) * 68719476736 = (8859567205 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.lo))) = q11EdgeS005G000082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P04.g.hi = N3.frac (35438268821) (274877906944) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (141753075284 : Int) * 274877906944 = (35438268821 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P04AtanValue.hi))) = q11EdgeS005G000082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P04.l.lo = N3.frac (672663263693) (2199023255552) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (672663263693 : Int) * 2199023255552 = (672663263693 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.lo) = q11EdgeS005G000082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P04.l.hi = N3.frac (672663263695) (2199023255552) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (672663263695 : Int) * 2199023255552 = (672663263695 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P04LogValue.hi) = q11EdgeS005G000082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P04.a.lo = N3.frac (365736361867) (549755813888) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (365736361867 : Int) * 549755813888 = (365736361867 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P04AtanValue.lo = q11EdgeS005G000082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P04.a.hi = N3.frac (91434090467) (137438953472) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (91434090467 : Int) * 137438953472 = (91434090467 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P04AtanValue.hi = q11EdgeS005G000082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P04_exact : edge (q11EdgeS005G000082X - pinnedEdge 4) q11EdgeS005G000082Y = q11EdgeS005G000082P04 := by
  rw [q11EdgeS005G000082P04U_exact]
  exact q11EdgeS005G000082P04AtU_exact

end Li2Lean.P0.Q11Data
end
