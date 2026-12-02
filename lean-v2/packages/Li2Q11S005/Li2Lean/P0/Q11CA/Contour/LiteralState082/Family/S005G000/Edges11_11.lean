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

def q11EdgeS005G000082F02U : Rat := ((1878892173829600928461 : Rat) / 459594294761086445000)
def q11EdgeS005G000082F02LogArgument : Rat := ((3771291173114565007781205622009353239828521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082F02AtanArgument : Rat := ((1878892173829600928461 : Rat) / 490973901787500000000)
theorem q11EdgeS005G000082F02U_exact : q11EdgeS005G000082X + frequencyEdge 2 = q11EdgeS005G000082F02U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 2 + (5 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (1878892173829600928461 : Int) * 459594294761086445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X + frequencyEdge 2) = N3.frac (1878892173829600928461) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082F02U = N3.frac (1878892173829600928461) (459594294761086445000) := by simp only [q11EdgeS005G000082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1878892173829600928461 : Int) * 459594294761086445000 = (1878892173829600928461 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X + frequencyEdge 2) = q11EdgeS005G000082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082F02LogArgument_exact : q11EdgeS005G000082F02U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082F02LogArgument := by
  have hBridge1 : q11EdgeS005G000082F02U = N3.frac (1878892173829600928461) (459594294761086445000) := by simp only [q11EdgeS005G000082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1878892173829600928461 : Int) * (1878892173829600928461 : Int) * (211226915776940411304742236762738025000000 : Int) = (3530235800878123312086049372009353239828521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02U * q11EdgeS005G000082F02U) = N3.frac (3530235800878123312086049372009353239828521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02U ^ 2) = (q11EdgeS005G000082F02U * q11EdgeS005G000082F02U) := pow_two q11EdgeS005G000082F02U
  have hBridge8 : (q11EdgeS005G000082F02U ^ 2) = N3.frac (3530235800878123312086049372009353239828521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3530235800878123312086049372009353239828521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (3771291173114565007781205622009353239828521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082F02U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (3771291173114565007781205622009353239828521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082F02LogArgument = N3.frac (3771291173114565007781205622009353239828521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3771291173114565007781205622009353239828521 : Int) * 211226915776940411304742236762738025000000 = (3771291173114565007781205622009353239828521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082F02U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082F02AtanArgument_exact : q11EdgeS005G000082F02U / q11EdgeS005G000082Y = q11EdgeS005G000082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G000082F02U = N3.frac (1878892173829600928461) (459594294761086445000) := by simp only [q11EdgeS005G000082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1878892173829600928461 : Int) * 91918858952217289 * (490973901787500000000 : Int) = (1878892173829600928461 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02U / q11EdgeS005G000082Y) = N3.frac (1878892173829600928461) (490973901787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082F02AtanArgument = N3.frac (1878892173829600928461) (490973901787500000000) := by simp only [q11EdgeS005G000082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1878892173829600928461 : Int) * 490973901787500000000 = (1878892173829600928461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F02U / q11EdgeS005G000082Y) = q11EdgeS005G000082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082F02LogK : Int := 4
def q11EdgeS005G000082F02LogDown : Rat := ((1226932444107 : Rat) / 1099511627776)
def q11EdgeS005G000082F02LogUp : Rat := ((306733111027 : Rat) / 274877906944)
def q11EdgeS005G000082F02LogY : Rat := ((127420816331 : Rat) / 2326444071883)
theorem q11EdgeS005G000082F02LogK_exact : logRed q11EdgeS005G000082F02LogArgument = q11EdgeS005G000082F02LogK := by
  have hBridge1 : q11EdgeS005G000082F02LogArgument = N3.frac (3771291173114565007781205622009353239828521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (85871956899768111696553275596271679313881 : Int) * 3771291173114565007781205622009353239828521 + (-1533176545626219228912565618565502843124695 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082F02LogArgument.num = (3771291173114565007781205622009353239828521 : Int) ∧ q11EdgeS005G000082F02LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (85871956899768111696553275596271679313881) (-1533176545626219228912565618565502843124695) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3771291173114565007781205622009353239828521 := by decide +kernel
  have hInt6 : (3771291173114565007781205622009353239828521 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3771291173114565007781205622009353239828521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3379630652431046580875875788203808400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3771291173114565007781205622009353239828521 : Int) * 1 * (3379630652431046580875875788203808400000000 : Int) = (3771291173114565007781205622009353239828521 : Int) * 211226915776940411304742236762738025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F02LogArgument / pow2z (4 : Int)) = N3.frac (3771291173114565007781205622009353239828521) (3379630652431046580875875788203808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3379630652431046580875875788203808400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3771291173114565007781205622009353239828521 : Int) * 3 ≤ (4 : Int) * 3379630652431046580875875788203808400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3379630652431046580875875788203808400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3379630652431046580875875788203808400000000 ≤ (3771291173114565007781205622009353239828521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 137 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3771291173114565007781205622009353239828521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G000082F02LogDown_exact : rdn (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK) = q11EdgeS005G000082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogArgument = N3.frac (3771291173114565007781205622009353239828521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379630652431046580875875788203808400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3771291173114565007781205622009353239828521 : Int) * 1 * (3379630652431046580875875788203808400000000 : Int) = (3771291173114565007781205622009353239828521 : Int) * 211226915776940411304742236762738025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK) = N3.frac (3771291173114565007781205622009353239828521) (3379630652431046580875875788203808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3379630652431046580875875788203808400000000 : Nat) := by decide +kernel
  have hInt17 : (1226932444107 : Int) * 3379630652431046580875875788203808400000000 ≤ (3771291173114565007781205622009353239828521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3771291173114565007781205622009353239828521 : Int) * 1099511627776 < ((1226932444107 : Int)+1) * 3379630652431046580875875788203808400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK)) = N3.frac (1226932444107) 1099511627776 := root129_rdn_cert (1226932444107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F02LogDown = N3.frac (1226932444107) (1099511627776) := by simp only [q11EdgeS005G000082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226932444107 : Int) * 1099511627776 = (1226932444107 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK)) = q11EdgeS005G000082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F02LogUp_exact : rup (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK) = q11EdgeS005G000082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G000082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogArgument = N3.frac (3771291173114565007781205622009353239828521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3379630652431046580875875788203808400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3771291173114565007781205622009353239828521 : Int) * 1 * (3379630652431046580875875788203808400000000 : Int) = (3771291173114565007781205622009353239828521 : Int) * 211226915776940411304742236762738025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK) = N3.frac (3771291173114565007781205622009353239828521) (3379630652431046580875875788203808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3379630652431046580875875788203808400000000 : Nat) := by decide +kernel
  have hInt17 : ((1226932444108 : Int)-1) * 3379630652431046580875875788203808400000000 < (3771291173114565007781205622009353239828521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3771291173114565007781205622009353239828521 : Int) * 1099511627776 ≤ (1226932444108 : Int) * 3379630652431046580875875788203808400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK)) = N3.frac (1226932444108) 1099511627776 := root129_rup_cert (1226932444108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082F02LogUp = N3.frac (306733111027) (274877906944) := by simp only [q11EdgeS005G000082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226932444108 : Int) * 274877906944 = (306733111027 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082F02LogArgument / pow2z q11EdgeS005G000082F02LogK)) = q11EdgeS005G000082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082F02LogY_exact : logCoordinate q11EdgeS005G000082F02LogDown = q11EdgeS005G000082F02LogY := by
  have hBridge1 : q11EdgeS005G000082F02LogDown = N3.frac (1226932444107) (1099511627776) := by simp only [q11EdgeS005G000082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1226932444107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (127420816331 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082F02LogDown - (1 : Rat)) = N3.frac (127420816331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1226932444107 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2326444071883 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082F02LogDown + (1 : Rat)) = N3.frac (2326444071883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (127420816331 : Int) * 1099511627776 * (2326444071883 : Int) = (127420816331 : Int) * 1099511627776 * (2326444071883 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082F02LogDown - (1 : Rat)) / (q11EdgeS005G000082F02LogDown + (1 : Rat))) = N3.frac (127420816331) (2326444071883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082F02LogDown = ((q11EdgeS005G000082F02LogDown - (1 : Rat)) / (q11EdgeS005G000082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082F02LogDown = N3.frac (127420816331) (2326444071883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127420816331 : Int) * 2326444071883 = (127420816331 : Int) * 2326444071883 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082F02LogDown = q11EdgeS005G000082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082F02LogH0 : Rat := ((16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772 : Rat) / 16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785)
def q11EdgeS005G000082F02LogH1 : Rat := ((992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467 : Rat) / 2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065)
def q11EdgeS005G000082F02LogH2 : Rat := ((110108459286424972473848719497737503946268818348222342216068361073673688874592 : Rat) / 549362407763955117136133447869759413953693497095061313338242741296862252969585)
def q11EdgeS005G000082F02LogH3 : Rat := ((2906834160292247274701252388095130132941343275161535 : Rat) / 20300358173026218962374426763100598521971369355391653)
def q11EdgeS005G000082F02LogH4 : Rat := ((59681886795505211909536628 : Rat) / 535821859940355773845403211)
def q11EdgeS005G000082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F02LogP1 : Rat := ((16236064434458436301561 : Rat) / 5412342019599553271165689)
def q11EdgeS005G000082F02LogP2 : Rat := ((263609788319886143018268265405536928131036721 : Rat) / 29293446137122971085677383496537660204864890844721)
def q11EdgeS005G000082F02LogP3 : Rat := ((4279985508715620318000989495615618710753388508519882448351920621481 : Rat) / 158546149426826873632361745416957983825019768281402976432393287531561977769)
def q11EdgeS005G000082F02LogP4 : Rat := ((69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841 : Rat) / 858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841)
def q11EdgeS005G000082F02LogP5 : Rat := ((1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801 : Rat) / 4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449)
def q11EdgeS005G000082F02LogP6 : Rat := ((18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361 : Rat) / 25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361)
theorem q11EdgeS005G000082F02LogH6_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 6 0 = q11EdgeS005G000082F02LogH6 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082F02LogH5_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 5 1 = q11EdgeS005G000082F02LogH5 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16236064434458436301561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5412342019599553271165689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH6)) = q11EdgeS005G000082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 5 0 q11EdgeS005G000082F02LogH6 q11EdgeS005G000082F02LogH5 q11EdgeS005G000082F02LogH6_exact hBridge32
theorem q11EdgeS005G000082F02LogH4_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 4 2 = q11EdgeS005G000082F02LogH4 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH4 = N3.frac (59681886795505211909536628) (535821859940355773845403211) := by simp only [q11EdgeS005G000082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59535762215595085982822579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16236064434458436301561 : Int) * (1 : Int) * (59535762215595085982822579 : Int) = (16236064434458436301561 : Int) * 5412342019599553271165689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH5) = N3.frac (16236064434458436301561) (59535762215595085982822579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59535762215595085982822579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (535821859940355773845403211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59535762215595085982822579 + (16236064434458436301561 : Int) * 9) * (535821859940355773845403211 : Int) = (59681886795505211909536628 : Int) * 9 * 59535762215595085982822579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH5)) = N3.frac (59681886795505211909536628) (535821859940355773845403211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (535821859940355773845403211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (535821859940355773845403211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59681886795505211909536628 : Int) * 535821859940355773845403211 = (59681886795505211909536628 : Int) * 535821859940355773845403211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH5)) = q11EdgeS005G000082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 4 1 q11EdgeS005G000082F02LogH5 q11EdgeS005G000082F02LogH4 q11EdgeS005G000082F02LogH5_exact hBridge32
theorem q11EdgeS005G000082F02LogH3_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 3 3 = q11EdgeS005G000082F02LogH3 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH3 = N3.frac (2906834160292247274701252388095130132941343275161535) (20300358173026218962374426763100598521971369355391653) := by simp only [q11EdgeS005G000082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F02LogH4 = N3.frac (59681886795505211909536628) (535821859940355773845403211) := by simp only [q11EdgeS005G000082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (535821859940355773845403211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2900051167575174137482060966157228360281624193627379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16236064434458436301561 : Int) * (59681886795505211909536628 : Int) * (2900051167575174137482060966157228360281624193627379 : Int) = (968998959581876745598774562557396094245583076308 : Int) * 5412342019599553271165689 * 535821859940355773845403211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH4) = N3.frac (968998959581876745598774562557396094245583076308) (2900051167575174137482060966157228360281624193627379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2900051167575174137482060966157228360281624193627379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20300358173026218962374426763100598521971369355391653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2900051167575174137482060966157228360281624193627379 + (968998959581876745598774562557396094245583076308 : Int) * 7) * (20300358173026218962374426763100598521971369355391653 : Int) = (2906834160292247274701252388095130132941343275161535 : Int) * 7 * 2900051167575174137482060966157228360281624193627379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH4)) = N3.frac (2906834160292247274701252388095130132941343275161535) (20300358173026218962374426763100598521971369355391653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20300358173026218962374426763100598521971369355391653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20300358173026218962374426763100598521971369355391653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2906834160292247274701252388095130132941343275161535 : Int) * 20300358173026218962374426763100598521971369355391653 = (2906834160292247274701252388095130132941343275161535 : Int) * 20300358173026218962374426763100598521971369355391653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH4)) = q11EdgeS005G000082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 3 2 q11EdgeS005G000082F02LogH4 q11EdgeS005G000082F02LogH3 q11EdgeS005G000082F02LogH4_exact hBridge32
theorem q11EdgeS005G000082F02LogH2_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 2 4 = q11EdgeS005G000082F02LogH2 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH2 = N3.frac (110108459286424972473848719497737503946268818348222342216068361073673688874592) (549362407763955117136133447869759413953693497095061313338242741296862252969585) := by simp only [q11EdgeS005G000082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F02LogH3 = N3.frac (2906834160292247274701252388095130132941343275161535) (20300358173026218962374426763100598521971369355391653) := by simp only [q11EdgeS005G000082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20300358173026218962374426763100598521971369355391653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (109872481552791023427226689573951882790738699419012262667648548259372450593917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16236064434458436301561 : Int) * (2906834160292247274701252388095130132941343275161535 : Int) * (109872481552791023427226689573951882790738699419012262667648548259372450593917 : Int) = (47195546726789809324405984757124231106023785842015909683962562860247656135 : Int) * 5412342019599553271165689 * 20300358173026218962374426763100598521971369355391653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH3) = N3.frac (47195546726789809324405984757124231106023785842015909683962562860247656135) (109872481552791023427226689573951882790738699419012262667648548259372450593917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109872481552791023427226689573951882790738699419012262667648548259372450593917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549362407763955117136133447869759413953693497095061313338242741296862252969585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 109872481552791023427226689573951882790738699419012262667648548259372450593917 + (47195546726789809324405984757124231106023785842015909683962562860247656135 : Int) * 5) * (549362407763955117136133447869759413953693497095061313338242741296862252969585 : Int) = (110108459286424972473848719497737503946268818348222342216068361073673688874592 : Int) * 5 * 109872481552791023427226689573951882790738699419012262667648548259372450593917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH3)) = N3.frac (110108459286424972473848719497737503946268818348222342216068361073673688874592) (549362407763955117136133447869759413953693497095061313338242741296862252969585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549362407763955117136133447869759413953693497095061313338242741296862252969585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549362407763955117136133447869759413953693497095061313338242741296862252969585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (110108459286424972473848719497737503946268818348222342216068361073673688874592 : Int) * 549362407763955117136133447869759413953693497095061313338242741296862252969585 = (110108459286424972473848719497737503946268818348222342216068361073673688874592 : Int) * 549362407763955117136133447869759413953693497095061313338242741296862252969585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH3)) = q11EdgeS005G000082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 2 3 q11EdgeS005G000082F02LogH3 q11EdgeS005G000082F02LogH2 q11EdgeS005G000082F02LogH3_exact hBridge32
theorem q11EdgeS005G000082F02LogH1_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 1 5 = q11EdgeS005G000082F02LogH1 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH1 = N3.frac (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467) (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065) := by simp only [q11EdgeS005G000082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F02LogH2 = N3.frac (110108459286424972473848719497737503946268818348222342216068361073673688874592) (549362407763955117136133447869759413953693497095061313338242741296862252969585) := by simp only [q11EdgeS005G000082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549362407763955117136133447869759413953693497095061313338242741296862252969585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16236064434458436301561 : Int) * (110108459286424972473848719497737503946268818348222342216068361073673688874592 : Int) * (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) = (1787728039753339229437932799288280667047908299403110517127541048125386689855306362431951748822838112 : Int) * 5412342019599553271165689 * 549362407763955117136133447869759413953693497095061313338242741296862252969585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH2) = N3.frac (1787728039753339229437932799288280667047908299403110517127541048125386689855306362431951748822838112) (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 + (1787728039753339229437932799288280667047908299403110517127541048125386689855306362431951748822838112 : Int) * 3) * (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) = (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467 : Int) * 3 * 2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH2)) = N3.frac (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467) (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467 : Int) * 2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 = (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467 : Int) * 2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH2)) = q11EdgeS005G000082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 1 4 q11EdgeS005G000082F02LogH2 q11EdgeS005G000082F02LogH1 q11EdgeS005G000082F02LogH2_exact hBridge32
theorem q11EdgeS005G000082F02LogH0_exact : hsum (q11EdgeS005G000082F02LogY ^ 2) 0 6 = q11EdgeS005G000082F02LogH0 := by
  have hBridge1 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge8 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082F02LogH0 = N3.frac (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772) (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785) := by simp only [q11EdgeS005G000082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082F02LogH1 = N3.frac (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467) (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065) := by simp only [q11EdgeS005G000082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16236064434458436301561 : Int) * (992900142549499386808204731950289559309841670978645553788875167228271087851366330315496938447093694467 : Int) * (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) = (16120790691416638547831283816068990499677444056420553420675720542588823191064502342895422339907142214146825386638695209162987 : Int) * 5412342019599553271165689 * 2973337243529238142736300397453003835928381288037727329815242878540437103484533071859194960094812569065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH1) = N3.frac (16120790691416638547831283816068990499677444056420553420675720542588823191064502342895422339907142214146825386638695209162987) (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 + (16120790691416638547831283816068990499677444056420553420675720542588823191064502342895422339907142214146825386638695209162987 : Int) * 1) * (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) = (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772 : Int) * 1 * 16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH1)) = N3.frac (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772) (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772 : Int) * 16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 = (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772 : Int) * 16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082F02LogY ^ 2) * q11EdgeS005G000082F02LogH1)) = q11EdgeS005G000082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 0 5 q11EdgeS005G000082F02LogH1 q11EdgeS005G000082F02LogH0 q11EdgeS005G000082F02LogH1_exact hBridge32
theorem q11EdgeS005G000082F02LogP0_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F02LogP0 := by
  have hBridge1 : q11EdgeS005G000082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082F02LogP1_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F02LogP1 := by
  have hBridge1 : q11EdgeS005G000082F02LogP1 = N3.frac (16236064434458436301561) (5412342019599553271165689) := by simp only [q11EdgeS005G000082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge10 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16236064434458436301561 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 1 * 5412342019599553271165689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogP0 * (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16236064434458436301561 : Int) * 5412342019599553271165689 = (16236064434458436301561 : Int) * 5412342019599553271165689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F02LogP0 * (q11EdgeS005G000082F02LogY ^ 2)) = q11EdgeS005G000082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 0 q11EdgeS005G000082F02LogP0 q11EdgeS005G000082F02LogP1 q11EdgeS005G000082F02LogP0_exact hBridge19
theorem q11EdgeS005G000082F02LogP2_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F02LogP2 := by
  have hBridge1 : q11EdgeS005G000082F02LogP2 = N3.frac (263609788319886143018268265405536928131036721) (29293446137122971085677383496537660204864890844721) := by simp only [q11EdgeS005G000082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F02LogP1 = N3.frac (16236064434458436301561) (5412342019599553271165689) := by simp only [q11EdgeS005G000082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge10 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge9.trans hBridge8
  have hInt11 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29293446137122971085677383496537660204864890844721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16236064434458436301561 : Int) * (16236064434458436301561 : Int) * (29293446137122971085677383496537660204864890844721 : Int) = (263609788319886143018268265405536928131036721 : Int) * 5412342019599553271165689 * 5412342019599553271165689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogP1 * (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (263609788319886143018268265405536928131036721) (29293446137122971085677383496537660204864890844721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29293446137122971085677383496537660204864890844721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29293446137122971085677383496537660204864890844721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (263609788319886143018268265405536928131036721 : Int) * 29293446137122971085677383496537660204864890844721 = (263609788319886143018268265405536928131036721 : Int) * 29293446137122971085677383496537660204864890844721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F02LogP1 * (q11EdgeS005G000082F02LogY ^ 2)) = q11EdgeS005G000082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 1 q11EdgeS005G000082F02LogP1 q11EdgeS005G000082F02LogP2 q11EdgeS005G000082F02LogP1_exact hBridge19
theorem q11EdgeS005G000082F02LogP3_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F02LogP3 := by
  have hBridge1 : q11EdgeS005G000082F02LogP3 = N3.frac (4279985508715620318000989495615618710753388508519882448351920621481) (158546149426826873632361745416957983825019768281402976432393287531561977769) := by simp only [q11EdgeS005G000082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F02LogP2 = N3.frac (263609788319886143018268265405536928131036721) (29293446137122971085677383496537660204864890844721) := by simp only [q11EdgeS005G000082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge10 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge9.trans hBridge8
  have hInt11 : (29293446137122971085677383496537660204864890844721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (158546149426826873632361745416957983825019768281402976432393287531561977769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (263609788319886143018268265405536928131036721 : Int) * (16236064434458436301561 : Int) * (158546149426826873632361745416957983825019768281402976432393287531561977769 : Int) = (4279985508715620318000989495615618710753388508519882448351920621481 : Int) * 29293446137122971085677383496537660204864890844721 * 5412342019599553271165689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogP2 * (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (4279985508715620318000989495615618710753388508519882448351920621481) (158546149426826873632361745416957983825019768281402976432393287531561977769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158546149426826873632361745416957983825019768281402976432393287531561977769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (158546149426826873632361745416957983825019768281402976432393287531561977769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4279985508715620318000989495615618710753388508519882448351920621481 : Int) * 158546149426826873632361745416957983825019768281402976432393287531561977769 = (4279985508715620318000989495615618710753388508519882448351920621481 : Int) * 158546149426826873632361745416957983825019768281402976432393287531561977769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F02LogP2 * (q11EdgeS005G000082F02LogY ^ 2)) = q11EdgeS005G000082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 2 q11EdgeS005G000082F02LogP2 q11EdgeS005G000082F02LogP3 q11EdgeS005G000082F02LogP2_exact hBridge19
theorem q11EdgeS005G000082F02LogP4_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F02LogP4 := by
  have hBridge1 : q11EdgeS005G000082F02LogP4 = N3.frac (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841) (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841) := by simp only [q11EdgeS005G000082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F02LogP3 = N3.frac (4279985508715620318000989495615618710753388508519882448351920621481) (158546149426826873632361745416957983825019768281402976432393287531561977769) := by simp only [q11EdgeS005G000082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge10 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge9.trans hBridge8
  have hInt11 : (158546149426826873632361745416957983825019768281402976432393287531561977769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4279985508715620318000989495615618710753388508519882448351920621481 : Int) * (16236064434458436301561 : Int) * (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 : Int) = (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841 : Int) * 158546149426826873632361745416957983825019768281402976432393287531561977769 * 5412342019599553271165689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogP3 * (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841) (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841 : Int) * 858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 = (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841 : Int) * 858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F02LogP3 * (q11EdgeS005G000082F02LogY ^ 2)) = q11EdgeS005G000082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 3 q11EdgeS005G000082F02LogP3 q11EdgeS005G000082F02LogP4 q11EdgeS005G000082F02LogP3_exact hBridge19
theorem q11EdgeS005G000082F02LogP5_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F02LogP5 := by
  have hBridge1 : q11EdgeS005G000082F02LogP5 = N3.frac (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801) (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449) := by simp only [q11EdgeS005G000082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F02LogP4 = N3.frac (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841) (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841) := by simp only [q11EdgeS005G000082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge10 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge9.trans hBridge8
  have hInt11 : (858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69490120498055180792693899636466626221676459574788503849341873165875772596236798250431841 : Int) * (16236064434458436301561 : Int) * (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 : Int) = (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801 : Int) * 858105986588524716518412813117750024798955638683326790711469806216576364642000886539450204933567841 * 5412342019599553271165689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogP4 * (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801) (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801 : Int) * 4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 = (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801 : Int) * 4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F02LogP4 * (q11EdgeS005G000082F02LogY ^ 2)) = q11EdgeS005G000082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 4 q11EdgeS005G000082F02LogP4 q11EdgeS005G000082F02LogP5 q11EdgeS005G000082F02LogP4_exact hBridge19
theorem q11EdgeS005G000082F02LogP6_exact : (q11EdgeS005G000082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F02LogP6 := by
  have hBridge1 : q11EdgeS005G000082F02LogP6 = N3.frac (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361) (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361) := by simp only [q11EdgeS005G000082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082F02LogP5 = N3.frac (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801) (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449) := by simp only [q11EdgeS005G000082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge10 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge9.trans hBridge8
  have hInt11 : (4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1128246073964704880873854003312299115025041247688335129876974249598887514190088161776462111537743082659152403801 : Int) * (16236064434458436301561 : Int) * (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 : Int) = (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361 : Int) * 4644363088483003037698679903290021059545957666683963278491503808786559544835244505017336542110906055230786880777195833007449 * 5412342019599553271165689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082F02LogP5 * (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361) (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361 : Int) * 25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 = (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361 : Int) * 25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082F02LogP5 * (q11EdgeS005G000082F02LogY ^ 2)) = q11EdgeS005G000082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02LogY ^ 2) 5 q11EdgeS005G000082F02LogP5 q11EdgeS005G000082F02LogP6 q11EdgeS005G000082F02LogP5_exact hBridge19
def q11EdgeS005G000082F02LogPositive : QI := ⟨((3169056088603 : Rat) / 1099511627776), ((3169056088605 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082F02LogPositive_exact : logPos q11EdgeS005G000082F02LogArgument q11EdgeS005G000082F02LogK = q11EdgeS005G000082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082F02LogArgument q11EdgeS005G000082F02LogK q11EdgeS005G000082F02LogDown q11EdgeS005G000082F02LogUp q11EdgeS005G000082F02LogY q11EdgeS005G000082F02LogH0 q11EdgeS005G000082F02LogP6 q11EdgeS005G000082F02LogPositive
    q11EdgeS005G000082F02LogDown_exact q11EdgeS005G000082F02LogUp_exact q11EdgeS005G000082F02LogY_exact q11EdgeS005G000082F02LogH0_exact q11EdgeS005G000082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F02LogDown = N3.frac (1226932444107) (1099511627776) := by simp only [q11EdgeS005G000082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F02LogUp = N3.frac (306733111027) (274877906944) := by simp only [q11EdgeS005G000082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F02LogY = N3.frac (127420816331) (2326444071883) := by simp only [q11EdgeS005G000082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082F02LogH0 = N3.frac (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772) (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785) := by simp only [q11EdgeS005G000082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F02LogP6 = N3.frac (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361) (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361) := by simp only [q11EdgeS005G000082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1226932444107 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2326444071883 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2326444071883 ≤ (127420816331 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (127420816331 : Int) * (16108838892285022164173757148715991961826420759116353313393736417988017646045186712227966540754196623588823367279622256579973772 : Int) * (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) = (2052601401799519302083448438016738664250356722850490449404446570402277041035510704585401476391053914191771804346537702674736594214809270532 : Int) * 2326444071883 * 16092718101593605525625925864899922971326743315059932759973060697445428822854122209885071118414289481374676541892983561370810785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0) = N3.frac (2052601401799519302083448438016738664250356722850490449404446570402277041035510704585401476391053914191771804346537702674736594214809270532) (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2052601401799519302083448438016738664250356722850490449404446570402277041035510704585401476391053914191771804346537702674736594214809270532 : Int) * (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) = (4105202803599038604166896876033477328500713445700980898808893140804554082071021409170802952782107828383543608693075405349473188429618541064 : Int) * 1 * 37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) = N3.frac (4105202803599038604166896876033477328500713445700980898808893140804554082071021409170802952782107828383543608693075405349473188429618541064) (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58479548946819059453788670718921559867255614909520733118451435855761143420408897717519906309086653268012694937314774516878281354901847695717706947783580458560763 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (127420816331 : Int) * (18318275954815707245061285581325992571290511470931415954360025707188647003027707998488619670695821851028394093214295454799573278633361 : Int) * (58479548946819059453788670718921559867255614909520733118451435855761143420408897717519906309086653268012694937314774516878281354901847695717706947783580458560763 : Int) = (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * 2326444071883 * 25136881498073715390422373076330277462688240103394695838855573085492701872874227357160465153823146663209363021777499231636911994075809615690850217361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) = N3.frac (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491) (58479548946819059453788670718921559867255614909520733118451435855761143420408897717519906309086653268012694937314774516878281354901847695717706947783580458560763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2326444071883 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (127420816331 : Int) * (127420816331 : Int) * (5412342019599553271165689 : Int) = (16236064434458436301561 : Int) * 2326444071883 * 2326444071883 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) = N3.frac (16236064434458436301561) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082F02LogY ^ 2) = (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogY) := pow_two q11EdgeS005G000082F02LogY
  have hBridge38 : (q11EdgeS005G000082F02LogY ^ 2) = N3.frac (16236064434458436301561) (5412342019599553271165689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5412342019599553271165689 - (16236064434458436301561 : Int) * 1) * (5412342019599553271165689 : Int) = (5396105955165094834864128 : Int) * 1 * 5412342019599553271165689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2)) = N3.frac (5396105955165094834864128) (5412342019599553271165689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58479548946819059453788670718921559867255614909520733118451435855761143420408897717519906309086653268012694937314774516878281354901847695717706947783580458560763 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5412342019599553271165689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58304120690186292201529763663843165243175325279183858749571841620152818988195743358815933329046847152963701087687356660089596603953372054803773974782920963915776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5396105955165094834864128 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * 5412342019599553271165689 * (58304120690186292201529763663843165243175325279183858749571841620152818988195743358815933329046847152963701087687356660089596603953372054803773974782920963915776 : Int) = (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * 58479548946819059453788670718921559867255614909520733118451435855761143420408897717519906309086653268012694937314774516878281354901847695717706947783580458560763 * (5396105955165094834864128 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))) = N3.frac (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491) (58304120690186292201529763663843165243175325279183858749571841620152818988195743358815933329046847152963701087687356660089596603953372054803773974782920963915776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (58304120690186292201529763663843165243175325279183858749571841620152818988195743358815933329046847152963701087687356660089596603953372054803773974782920963915776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * (29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 : Int) = (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * 1 * 58304120690186292201529763663843165243175325279183858749571841620152818988195743358815933329046847152963701087687356660089596603953372054803773974782920963915776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2)))) = N3.frac (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491) (29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G000082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G000082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G000082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((306733111027 : Int) * 1099511627776 - (1226932444107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082F02LogUp - q11EdgeS005G000082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1226932444107 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1226932444107 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1226932444107 : Int) = (1 : Int) * 1099511627776 * (1226932444107 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082F02LogUp - q11EdgeS005G000082F02LogDown) / q11EdgeS005G000082F02LogDown) = N3.frac (1) (1226932444107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3741181077620287082931493168429936436437083372080964269764193170626472551742560198857355721947172692315170819793272052355749115420341373516575496715237428517928960 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4105202803599038604166896876033477328500713445700980898808893140804554082071021409170802952782107828383543608693075405349473188429618541064 : Int) * 29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 - (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * 37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155) * (3741181077620287082931493168429936436437083372080964269764193170626472551742560198857355721947172692315170819793272052355749115420341373516575496715237428517928960 : Int) = (410224246215948134215651191806242532051897332081790518354867855333790502327582019714583928385209509609607610121643719380287794898002333194408782603091305359526103 : Int) * 37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 * 29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) = N3.frac (410224246215948134215651191806242532051897332081790518354867855333790502327582019714583928385209509609607610121643719380287794898002333194408782603091305359526103) (3741181077620287082931493168429936436437083372080964269764193170626472551742560198857355721947172692315170819793272052355749115420341373516575496715237428517928960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3741181077620287082931493168429936436437083372080964269764193170626472551742560198857355721947172692315170819793272052355749115420341373516575496715237428517928960 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (356786830675152500432156864970201152461727463920685221649569813788077597784286517987952778048245686751858789424254613147330199758562219001443433448337309696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((410224246215948134215651191806242532051897332081790518354867855333790502327582019714583928385209509609607610121643719380287794898002333194408782603091305359526103 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3741181077620287082931493168429936436437083372080964269764193170626472551742560198857355721947172692315170819793272052355749115420341373516575496715237428517928960) * (356786830675152500432156864970201152461727463920685221649569813788077597784286517987952778048245686751858789424254613147330199758562219001443433448337309696000000000000000000000 : Int) = (1028345175731928608692711092196075204131664418712487696338435364622985271729833084664766973914253363657308677068770179245233563307496369621967422815530604871364461084146099563303 : Int) * 3741181077620287082931493168429936436437083372080964269764193170626472551742560198857355721947172692315170819793272052355749115420341373516575496715237428517928960 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogK : Rat) * L2.lo)) = N3.frac (1028345175731928608692711092196075204131664418712487696338435364622985271729833084664766973914253363657308677068770179245233563307496369621967422815530604871364461084146099563303) (356786830675152500432156864970201152461727463920685221649569813788077597784286517987952778048245686751858789424254613147330199758562219001443433448337309696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11223543232860861248794479505289809309311250116242892809292579511879417655227680596572067165841518076945512459379816157067247346261024120549726490145712285553786880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4105202803599038604166896876033477328500713445700980898808893140804554082071021409170802952782107828383543608693075405349473188429618541064 : Int) * 29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 + (2334129675939145887826820076896877862862678685780600597818271914284122976141187181779318032653446019048985447217344034569584539153916978670218491 : Int) * 37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155) * (11223543232860861248794479505289809309311250116242892809292579511879417655227680596572067165841518076945512459379816157067247346261024120549726490145712285553786880 : Int) = (1230672738647846199926804048561061222807151206841325959327191617063831827052120057918443413869758498903707973518365825859657742048913618163321496325347492146816379 : Int) * 37438808627936689310312427471409665343706436972741579926295913806351255326825795563676731206176780483181598782483554109343091867916531658155 * 29152060345093146100764881831921582621587662639591929374785920810076409494097871679407966664523423576481850543843678330044798301976686027401886987391460481957888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) = N3.frac (1230672738647846199926804048561061222807151206841325959327191617063831827052120057918443413869758498903707973518365825859657742048913618163321496325347492146816379) (11223543232860861248794479505289809309311250116242892809292579511879417655227680596572067165841518076945512459379816157067247346261024120549726490145712285553786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11223543232860861248794479505289809309311250116242892809292579511879417655227680596572067165841518076945512459379816157067247346261024120549726490145712285553786880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1226932444107 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1247060359206762360977164389476645478812361124026988089921397723542157517247520066285785240649057564105056939931090684118583038473447124505525165571745809505976320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1230672738647846199926804048561061222807151206841325959327191617063831827052120057918443413869758498903707973518365825859657742048913618163321496325347492146816379 : Int) * 1226932444107 + (1 : Int) * 11223543232860861248794479505289809309311250116242892809292579511879417655227680596572067165841518076945512459379816157067247346261024120549726490145712285553786880) * (1247060359206762360977164389476645478812361124026988089921397723542157517247520066285785240649057564105056939931090684118583038473447124505525165571745809505976320 : Int) = (136741415406332649508323828171274802433194864484675676444576556075886490074815282010484310710452287586534422928575907255239468433452466137400008582153628520878691 : Int) * 11223543232860861248794479505289809309311250116242892809292579511879417655227680596572067165841518076945512459379816157067247346261024120549726490145712285553786880 * 1226932444107 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogUp - q11EdgeS005G000082F02LogDown) / q11EdgeS005G000082F02LogDown)) = N3.frac (136741415406332649508323828171274802433194864484675676444576556075886490074815282010484310710452287586534422928575907255239468433452466137400008582153628520878691) (1247060359206762360977164389476645478812361124026988089921397723542157517247520066285785240649057564105056939931090684118583038473447124505525165571745809505976320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1247060359206762360977164389476645478812361124026988089921397723542157517247520066285785240649057564105056939931090684118583038473447124505525165571745809505976320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (118928943558384166810718954990067050820575821306895073883189937929359199261428839329317592682748562250619596474751537715776733252854073000481144482779103232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((136741415406332649508323828171274802433194864484675676444576556075886490074815282010484310710452287586534422928575907255239468433452466137400008582153628520878691 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1247060359206762360977164389476645478812361124026988089921397723542157517247520066285785240649057564105056939931090684118583038473447124505525165571745809505976320) * (118928943558384166810718954990067050820575821306895073883189937929359199261428839329317592682748562250619596474751537715776733252854073000481144482779103232000000000000000000000 : Int) = (342781725244073153883932980827458081437907369270471294513776211908064106873503849183839220630144721490500326640208571366538733878731450594407887874197296811203476061647947777779 : Int) * 1247060359206762360977164389476645478812361124026988089921397723542157517247520066285785240649057564105056939931090684118583038473447124505525165571745809505976320 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogUp - q11EdgeS005G000082F02LogDown) / q11EdgeS005G000082F02LogDown)) + ((q11EdgeS005G000082F02LogK : Rat) * L2.hi)) = N3.frac (342781725244073153883932980827458081437907369270471294513776211908064106873503849183839220630144721490500326640208571366538733878731450594407887874197296811203476061647947777779) (118928943558384166810718954990067050820575821306895073883189937929359199261428839329317592682748562250619596474751537715776733252854073000481144482779103232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (356786830675152500432156864970201152461727463920685221649569813788077597784286517987952778048245686751858789424254613147330199758562219001443433448337309696000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3169056088603 : Int) * 356786830675152500432156864970201152461727463920685221649569813788077597784286517987952778048245686751858789424254613147330199758562219001443433448337309696000000000000000000000 ≤ (1028345175731928608692711092196075204131664418712487696338435364622985271729833084664766973914253363657308677068770179245233563307496369621967422815530604871364461084146099563303 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1028345175731928608692711092196075204131664418712487696338435364622985271729833084664766973914253363657308677068770179245233563307496369621967422815530604871364461084146099563303 : Int) * 1099511627776 < ((3169056088603 : Int)+1) * 356786830675152500432156864970201152461727463920685221649569813788077597784286517987952778048245686751858789424254613147330199758562219001443433448337309696000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogK : Rat) * L2.lo))) = N3.frac (3169056088603) 1099511627776 := root129_rdn_cert (3169056088603 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (118928943558384166810718954990067050820575821306895073883189937929359199261428839329317592682748562250619596474751537715776733252854073000481144482779103232000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3169056088605 : Int)-1) * 118928943558384166810718954990067050820575821306895073883189937929359199261428839329317592682748562250619596474751537715776733252854073000481144482779103232000000000000000000000 < (342781725244073153883932980827458081437907369270471294513776211908064106873503849183839220630144721490500326640208571366538733878731450594407887874197296811203476061647947777779 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (342781725244073153883932980827458081437907369270471294513776211908064106873503849183839220630144721490500326640208571366538733878731450594407887874197296811203476061647947777779 : Int) * 1099511627776 ≤ (3169056088605 : Int) * 118928943558384166810718954990067050820575821306895073883189937929359199261428839329317592682748562250619596474751537715776733252854073000481144482779103232000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogUp - q11EdgeS005G000082F02LogDown) / q11EdgeS005G000082F02LogDown)) + ((q11EdgeS005G000082F02LogK : Rat) * L2.hi))) = N3.frac (3169056088605) 1099511627776 := root129_rup_cert (3169056088605 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082F02LogPositive.lo = N3.frac (3169056088603) (1099511627776) := by simp only [q11EdgeS005G000082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082F02LogPositive.hi = N3.frac (3169056088605) (1099511627776) := by simp only [q11EdgeS005G000082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3169056088603 : Int) * 1099511627776 = (3169056088603 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogK : Rat) * L2.lo))) = q11EdgeS005G000082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3169056088605 : Int) * 1099511627776 = (3169056088605 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082F02LogY * q11EdgeS005G000082F02LogP6) / ((1 : Rat) - (q11EdgeS005G000082F02LogY ^ 2))))) + ((q11EdgeS005G000082F02LogUp - q11EdgeS005G000082F02LogDown) / q11EdgeS005G000082F02LogDown)) + ((q11EdgeS005G000082F02LogK : Rat) * L2.hi))) = q11EdgeS005G000082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082F02LogValue : QI := ⟨((3169056088603 : Rat) / 1099511627776), ((3169056088605 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G000082F02LogValue_exact : logI q11EdgeS005G000082F02LogArgument = q11EdgeS005G000082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082F02LogArgument q11EdgeS005G000082F02LogK q11EdgeS005G000082F02LogPositive q11EdgeS005G000082F02LogValue q11EdgeS005G000082F02LogK_exact q11EdgeS005G000082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F02LogArgument = N3.frac (3771291173114565007781205622009353239828521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (3771291173114565007781205622009353239828521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F02LogPositive.lo = N3.frac (3169056088603) (1099511627776) := by simp only [q11EdgeS005G000082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082F02LogPositive.hi = N3.frac (3169056088605) (1099511627776) := by simp only [q11EdgeS005G000082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082F02LogValue.lo = N3.frac (3169056088603) (1099511627776) := by simp only [q11EdgeS005G000082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082F02LogValue.hi = N3.frac (3169056088605) (1099511627776) := by simp only [q11EdgeS005G000082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3169056088603 : Int) * 1099511627776 = (3169056088603 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082F02LogPositive.lo = q11EdgeS005G000082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3169056088605 : Int) * 1099511627776 = (3169056088605 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082F02LogPositive.hi = q11EdgeS005G000082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082F02AtanMagnitude : Rat := ((1878892173829600928461 : Rat) / 490973901787500000000)
def q11EdgeS005G000082F02AtanReduced : Rat := ((490973901787500000000 : Rat) / 1878892173829600928461)
def q11EdgeS005G000082F02AtanRatio : Rat := ((85003433320399071539 : Rat) / 8006542597105903713844)
def q11EdgeS005G000082F02AtanDown : Rat := ((364788633 : Rat) / 34359738368)
def q11EdgeS005G000082F02AtanUp : Rat := ((11673236257 : Rat) / 1099511627776)
def q11EdgeS005G000082F02AtanIndex : Nat := 1
theorem q11EdgeS005G000082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082F02AtanArgument = q11EdgeS005G000082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082F02AtanArgument = N3.frac (1878892173829600928461) (490973901787500000000) := by simp only [q11EdgeS005G000082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 490973901787500000000 ≤ (1878892173829600928461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082F02AtanMagnitude = N3.frac (1878892173829600928461) (490973901787500000000) := by simp only [q11EdgeS005G000082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1878892173829600928461 : Int) * 490973901787500000000 = (1878892173829600928461 : Int) * 490973901787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082F02AtanArgument = q11EdgeS005G000082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082F02AtanMagnitude = q11EdgeS005G000082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G000082F02AtanMagnitude = N3.frac (1878892173829600928461) (490973901787500000000) := by simp only [q11EdgeS005G000082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 490973901787500000000 < (1878892173829600928461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (490973901787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 490973901787500000000 * (1878892173829600928461 : Int) = (490973901787500000000 : Int) * 1 * (1878892173829600928461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082F02AtanMagnitude) = N3.frac (490973901787500000000) (1878892173829600928461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082F02AtanReduced = N3.frac (490973901787500000000) (1878892173829600928461) := by simp only [q11EdgeS005G000082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (490973901787500000000 : Int) * 1878892173829600928461 = (490973901787500000000 : Int) * 1878892173829600928461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082F02AtanMagnitude) = q11EdgeS005G000082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082F02AtanIndex_exact : atIdx q11EdgeS005G000082F02AtanReduced = q11EdgeS005G000082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G000082F02AtanReduced = N3.frac (490973901787500000000) (1878892173829600928461) := by simp only [q11EdgeS005G000082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1878892173829600928461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1878892173829600928461 ≤ (490973901787500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1878892173829600928461 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (490973901787500000000 : Int) * 8 < (3 : Int) * 1878892173829600928461 := by decide +kernel
  have hBridge25 : q11EdgeS005G000082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G000082F02AtanIndex]
theorem q11EdgeS005G000082F02AtanRatio_exact : (q11EdgeS005G000082F02AtanReduced - (q11EdgeS005G000082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082F02AtanReduced * ((q11EdgeS005G000082F02AtanIndex : Rat) / 4)) = q11EdgeS005G000082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G000082F02AtanReduced = N3.frac (490973901787500000000) (1878892173829600928461) := by simp only [q11EdgeS005G000082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G000082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G000082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7515568695318403713844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((490973901787500000000 : Int) * 4 - (1 : Int) * 1878892173829600928461) * (7515568695318403713844 : Int) = (85003433320399071539 : Int) * 1878892173829600928461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082F02AtanReduced - ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (85003433320399071539) (7515568695318403713844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (490973901787500000000 : Int) * (1 : Int) * (1878892173829600928461 : Int) = (122743475446875000000 : Int) * 1878892173829600928461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082F02AtanReduced * ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (122743475446875000000) (1878892173829600928461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1878892173829600928461 + (122743475446875000000 : Int) * 1) * (1878892173829600928461 : Int) = (2001635649276475928461 : Int) * 1 * 1878892173829600928461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082F02AtanReduced * ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2001635649276475928461) (1878892173829600928461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7515568695318403713844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1878892173829600928461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8006542597105903713844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2001635649276475928461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (85003433320399071539 : Int) * 1878892173829600928461 * (8006542597105903713844 : Int) = (85003433320399071539 : Int) * 7515568695318403713844 * (2001635649276475928461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082F02AtanReduced - ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F02AtanReduced * ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (85003433320399071539) (8006542597105903713844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082F02AtanRatio = N3.frac (85003433320399071539) (8006542597105903713844) := by simp only [q11EdgeS005G000082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8006542597105903713844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8006542597105903713844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (85003433320399071539 : Int) * 8006542597105903713844 = (85003433320399071539 : Int) * 8006542597105903713844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082F02AtanReduced - ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082F02AtanReduced * ((q11EdgeS005G000082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082F02AtanDown_exact : rdn q11EdgeS005G000082F02AtanRatio = q11EdgeS005G000082F02AtanDown := by
  have hBridge1 : q11EdgeS005G000082F02AtanRatio = N3.frac (85003433320399071539) (8006542597105903713844) := by simp only [q11EdgeS005G000082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8006542597105903713844 : Nat) := by decide +kernel
  have hInt3 : (11673236256 : Int) * 8006542597105903713844 ≤ (85003433320399071539 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (85003433320399071539 : Int) * 1099511627776 < ((11673236256 : Int)+1) * 8006542597105903713844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082F02AtanRatio) = N3.frac (11673236256) 1099511627776 := root129_rdn_cert (11673236256 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11673236256 : Int) * 34359738368 = (364788633 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082F02AtanRatio) = q11EdgeS005G000082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082F02AtanUp_exact : rup q11EdgeS005G000082F02AtanRatio = q11EdgeS005G000082F02AtanUp := by
  have hBridge1 : q11EdgeS005G000082F02AtanRatio = N3.frac (85003433320399071539) (8006542597105903713844) := by simp only [q11EdgeS005G000082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8006542597105903713844 : Nat) := by decide +kernel
  have hInt3 : ((11673236257 : Int)-1) * 8006542597105903713844 < (85003433320399071539 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (85003433320399071539 : Int) * 1099511627776 ≤ (11673236257 : Int) * 8006542597105903713844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082F02AtanRatio) = N3.frac (11673236257) 1099511627776 := root129_rup_cert (11673236257 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082F02AtanUp = N3.frac (11673236257) (1099511627776) := by simp only [q11EdgeS005G000082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11673236257 : Int) * 1099511627776 = (11673236257 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082F02AtanRatio) = q11EdgeS005G000082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082F02AtanH0 : Rat := ((80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263 : Rat) / (35 * 2 ^ 350))
def q11EdgeS005G000082F02AtanH1 : Rat := ((67988813259159382036724318516236627784253872148520553541640377732862621545147901866779 : Rat) / (105 * 2 ^ 280))
def q11EdgeS005G000082F02AtanH2 : Rat := ((11517604614785606403858304198744117176181578808618593865943245543 : Rat) / (35 * 2 ^ 210))
def q11EdgeS005G000082F02AtanH3 : Rat := ((1393674395570094336530588482123267332736725 : Rat) / (7 * 2 ^ 140))
def q11EdgeS005G000082F02AtanH4 : Rat := ((1180482744651875478133 : Rat) / (9 * 2 ^ 70))
def q11EdgeS005G000082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082F02AtanP1 : Rat := ((133070746766008689 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G000082F02AtanP2 : Rat := ((17707823644863211962193299623498721 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G000082F02AtanP3 : Rat := ((2356393316022733459010056756589300942696314866386769 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G000082F02AtanP4 : Rat := ((313567018237576649124565425234407505993664397262245951291813088635841 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G000082F02AtanP5 : Rat := ((41726597278064990484991347594671190769112403975293933626709441741935084666367362822449 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G000082F02AtanP6 : Rat := ((5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G000082F02AtanH6_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 6 0 = q11EdgeS005G000082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082F02AtanH5_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 5 1 = q11EdgeS005G000082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-133070746766008689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH6)) = q11EdgeS005G000082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F02AtanDown ^ 2) 5 0 q11EdgeS005G000082F02AtanH6 q11EdgeS005G000082F02AtanH5 q11EdgeS005G000082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3eec3d40efdaad06 : q11EdgeS005G000082F02AtanH4 = N3.frac (1180482744651875478133) (((9 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanH4_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 4 2 = q11EdgeS005G000082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH4 = N3.frac (1180482744651875478133) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3eec3d40efdaad06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-133070746766008689 : Int) * (1 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (-12097340615091699 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH5) = N3.frac (-12097340615091699) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 70 : Nat) : Int) + (-12097340615091699 : Int) * 9) * (((9 * 2 ^ 70 : Nat) : Int) : Int) = (1180482744651875478133 : Int) * 9 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH5)) = N3.frac (1180482744651875478133) (((9 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1180482744651875478133 : Int) * ((9 * 2 ^ 70 : Nat) : Int) = (1180482744651875478133 : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH5)) = q11EdgeS005G000082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F02AtanDown ^ 2) 4 1 q11EdgeS005G000082F02AtanH5 q11EdgeS005G000082F02AtanH4 q11EdgeS005G000082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e34d6df5410015cd : q11EdgeS005G000082F02AtanH3 = N3.frac (1393674395570094336530588482123267332736725) (((7 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanH3_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 3 3 = q11EdgeS005G000082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH3 = N3.frac (1393674395570094336530588482123267332736725) (((7 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e34d6df5410015cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F02AtanH4 = N3.frac (1180482744651875478133) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3eec3d40efdaad06
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-133070746766008689 : Int) * (1180482744651875478133 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (-17454191152801402199129988179323055293 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH4) = N3.frac (-17454191152801402199129988179323055293) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 140 : Nat) : Int) + (-17454191152801402199129988179323055293 : Int) * 7) * (((7 * 2 ^ 140 : Nat) : Int) : Int) = (1393674395570094336530588482123267332736725 : Int) * 7 * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH4)) = N3.frac (1393674395570094336530588482123267332736725) (((7 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1393674395570094336530588482123267332736725 : Int) * ((7 * 2 ^ 140 : Nat) : Int) = (1393674395570094336530588482123267332736725 : Int) * ((7 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH4)) = q11EdgeS005G000082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F02AtanDown ^ 2) 3 2 q11EdgeS005G000082F02AtanH4 q11EdgeS005G000082F02AtanH3 q11EdgeS005G000082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3dbd92722659cfa4 : q11EdgeS005G000082F02AtanH2 = N3.frac (11517604614785606403858304198744117176181578808618593865943245543) (((35 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanH2_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 2 4 = q11EdgeS005G000082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH2 = N3.frac (11517604614785606403858304198744117176181578808618593865943245543) (((35 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3dbd92722659cfa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F02AtanH3 = N3.frac (1393674395570094336530588482123267332736725) (((7 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e34d6df5410015cd
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-133070746766008689 : Int) * (1393674395570094336530588482123267332736725 : Int) * (((7 * 2 ^ 210 : Nat) : Int) : Int) = (-185457292567178245296015831467271739514450163293035499403525 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((7 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH3) = N3.frac (-185457292567178245296015831467271739514450163293035499403525) (((7 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 210 : Nat) : Int) + (-185457292567178245296015831467271739514450163293035499403525 : Int) * 5) * (((35 * 2 ^ 210 : Nat) : Int) : Int) = (11517604614785606403858304198744117176181578808618593865943245543 : Int) * 5 * ((7 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH3)) = N3.frac (11517604614785606403858304198744117176181578808618593865943245543) (((35 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (11517604614785606403858304198744117176181578808618593865943245543 : Int) * ((35 * 2 ^ 210 : Nat) : Int) = (11517604614785606403858304198744117176181578808618593865943245543 : Int) * ((35 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH3)) = q11EdgeS005G000082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F02AtanDown ^ 2) 2 3 q11EdgeS005G000082F02AtanH3 q11EdgeS005G000082F02AtanH2 q11EdgeS005G000082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a54361e44fc8632c : q11EdgeS005G000082F02AtanH1 = N3.frac (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779) (((105 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanH1_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 1 5 = q11EdgeS005G000082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH1 = N3.frac (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779) (((105 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a54361e44fc8632c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F02AtanH2 = N3.frac (11517604614785606403858304198744117176181578808618593865943245543) (((35 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3dbd92722659cfa4
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-133070746766008689 : Int) * (11517604614785606403858304198744117176181578808618593865943245543 : Int) * (((35 * 2 ^ 280 : Nat) : Int) : Int) = (-1532656247045148485616074195511316076789072768109900724352202666342812344798523127 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((35 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH2) = N3.frac (-1532656247045148485616074195511316076789072768109900724352202666342812344798523127) (((35 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 280 : Nat) : Int) + (-1532656247045148485616074195511316076789072768109900724352202666342812344798523127 : Int) * 3) * (((105 * 2 ^ 280 : Nat) : Int) : Int) = (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779 : Int) * 3 * ((35 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH2)) = N3.frac (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779) (((105 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779 : Int) * ((105 * 2 ^ 280 : Nat) : Int) = (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779 : Int) * ((105 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH2)) = q11EdgeS005G000082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F02AtanDown ^ 2) 1 4 q11EdgeS005G000082F02AtanH2 q11EdgeS005G000082F02AtanH1 q11EdgeS005G000082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2acd6e61a02806cb : q11EdgeS005G000082F02AtanH0 = N3.frac (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263) (((35 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanH0_exact : hsum (-q11EdgeS005G000082F02AtanDown ^ 2) 0 6 = q11EdgeS005G000082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge8 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (-133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082F02AtanH0 = N3.frac (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263) (((35 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2acd6e61a02806cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082F02AtanH1 = N3.frac (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779) (((105 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a54361e44fc8632c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-133070746766008689 : Int) * (67988813259159382036724318516236627784253872148520553541640377732862621545147901866779 : Int) * (((35 * 2 ^ 350 : Nat) : Int) : Int) = (-3015774050710350670613466645766188750938611427663178767926956545540023473714464309549657589068678147577 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((105 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH1) = N3.frac (-3015774050710350670613466645766188750938611427663178767926956545540023473714464309549657589068678147577) (((35 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 350 : Nat) : Int) + (-3015774050710350670613466645766188750938611427663178767926956545540023473714464309549657589068678147577 : Int) * 1) * (((35 * 2 ^ 350 : Nat) : Int) : Int) = (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263 : Int) * 1 * ((35 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH1)) = N3.frac (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263) (((35 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263 : Int) * ((35 * 2 ^ 350 : Nat) : Int) = (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263 : Int) * ((35 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082F02AtanDown ^ 2)) * q11EdgeS005G000082F02AtanH1)) = q11EdgeS005G000082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082F02AtanDown ^ 2) 0 5 q11EdgeS005G000082F02AtanH1 q11EdgeS005G000082F02AtanH0 q11EdgeS005G000082F02AtanH1_exact hBridge33
theorem q11EdgeS005G000082F02AtanP0_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d36dc3836a900a62 : q11EdgeS005G000082F02AtanP1 = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanP1_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP1 = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d36dc3836a900a62
  have hBridge2 : q11EdgeS005G000082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge10 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (133070746766008689 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F02AtanP0 * (q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133070746766008689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (133070746766008689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F02AtanP0 * (q11EdgeS005G000082F02AtanDown ^ 2)) = q11EdgeS005G000082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02AtanDown ^ 2) 0 q11EdgeS005G000082F02AtanP0 q11EdgeS005G000082F02AtanP1 q11EdgeS005G000082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6d6ca66853c1977 : q11EdgeS005G000082F02AtanP2 = N3.frac (17707823644863211962193299623498721) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanP2_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP2 = N3.frac (17707823644863211962193299623498721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b6d6ca66853c1977
  have hBridge2 : q11EdgeS005G000082F02AtanP1 = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d36dc3836a900a62
  have hBridge3 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge10 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133070746766008689 : Int) * (133070746766008689 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (17707823644863211962193299623498721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F02AtanP1 * (q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (17707823644863211962193299623498721) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17707823644863211962193299623498721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (17707823644863211962193299623498721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F02AtanP1 * (q11EdgeS005G000082F02AtanDown ^ 2)) = q11EdgeS005G000082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02AtanDown ^ 2) 1 q11EdgeS005G000082F02AtanP1 q11EdgeS005G000082F02AtanP2 q11EdgeS005G000082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_629f544d220a1779 : q11EdgeS005G000082F02AtanP3 = N3.frac (2356393316022733459010056756589300942696314866386769) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanP3_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP3 = N3.frac (2356393316022733459010056756589300942696314866386769) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_629f544d220a1779
  have hBridge2 : q11EdgeS005G000082F02AtanP2 = N3.frac (17707823644863211962193299623498721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b6d6ca66853c1977
  have hBridge3 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge10 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17707823644863211962193299623498721 : Int) * (133070746766008689 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (2356393316022733459010056756589300942696314866386769 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F02AtanP2 * (q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (2356393316022733459010056756589300942696314866386769) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2356393316022733459010056756589300942696314866386769 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (2356393316022733459010056756589300942696314866386769 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F02AtanP2 * (q11EdgeS005G000082F02AtanDown ^ 2)) = q11EdgeS005G000082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02AtanDown ^ 2) 2 q11EdgeS005G000082F02AtanP2 q11EdgeS005G000082F02AtanP3 q11EdgeS005G000082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1914b0fb727768df : q11EdgeS005G000082F02AtanP4 = N3.frac (313567018237576649124565425234407505993664397262245951291813088635841) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanP4_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP4 = N3.frac (313567018237576649124565425234407505993664397262245951291813088635841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1914b0fb727768df
  have hBridge2 : q11EdgeS005G000082F02AtanP3 = N3.frac (2356393316022733459010056756589300942696314866386769) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_629f544d220a1779
  have hBridge3 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge10 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2356393316022733459010056756589300942696314866386769 : Int) * (133070746766008689 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (313567018237576649124565425234407505993664397262245951291813088635841 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F02AtanP3 * (q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (313567018237576649124565425234407505993664397262245951291813088635841) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (313567018237576649124565425234407505993664397262245951291813088635841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (313567018237576649124565425234407505993664397262245951291813088635841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F02AtanP3 * (q11EdgeS005G000082F02AtanDown ^ 2)) = q11EdgeS005G000082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02AtanDown ^ 2) 3 q11EdgeS005G000082F02AtanP3 q11EdgeS005G000082F02AtanP4 q11EdgeS005G000082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43b205ff366b560e : q11EdgeS005G000082F02AtanP5 = N3.frac (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanP5_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP5 = N3.frac (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_43b205ff366b560e
  have hBridge2 : q11EdgeS005G000082F02AtanP4 = N3.frac (313567018237576649124565425234407505993664397262245951291813088635841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1914b0fb727768df
  have hBridge3 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge10 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (313567018237576649124565425234407505993664397262245951291813088635841 : Int) * (133070746766008689 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F02AtanP4 * (q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F02AtanP4 * (q11EdgeS005G000082F02AtanDown ^ 2)) = q11EdgeS005G000082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02AtanDown ^ 2) 4 q11EdgeS005G000082F02AtanP4 q11EdgeS005G000082F02AtanP5 q11EdgeS005G000082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a56927cbd173e56 : q11EdgeS005G000082F02AtanP6 = N3.frac (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanP6_exact : (q11EdgeS005G000082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G000082F02AtanP6 = N3.frac (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_3a56927cbd173e56
  have hBridge2 : q11EdgeS005G000082F02AtanP5 = N3.frac (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_43b205ff366b560e
  have hBridge3 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364788633 : Int) * (364788633 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (133070746766008689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082F02AtanDown ^ 2) = (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanDown) := pow_two q11EdgeS005G000082F02AtanDown
  have hBridge10 : (q11EdgeS005G000082F02AtanDown ^ 2) = N3.frac (133070746766008689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41726597278064990484991347594671190769112403975293933626709441741935084666367362822449 : Int) * (133070746766008689 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082F02AtanP5 * (q11EdgeS005G000082F02AtanDown ^ 2)) = N3.frac (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082F02AtanP5 * (q11EdgeS005G000082F02AtanDown ^ 2)) = q11EdgeS005G000082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082F02AtanDown ^ 2) 5 q11EdgeS005G000082F02AtanP5 q11EdgeS005G000082F02AtanP6 q11EdgeS005G000082F02AtanP5_exact hBridge19
def q11EdgeS005G000082F02AtanSeries : QI := ⟨((449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293 : Rat) / (455 * 2 ^ 455)), ((449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643 : Rat) / (455 * 2 ^ 455))⟩
def q11EdgeS005G000082F02AtanShifted : QI := ⟨((1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093 : Rat) / (43392181396484375 * 2 ^ 455)), ((1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331 : Rat) / (43392181396484375 * 2 ^ 455))⟩
def q11EdgeS005G000082F02AtanPositive : QI := ⟨((5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789 : Rat) / (43392181396484375 * 2 ^ 455)), ((5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747 : Rat) / (43392181396484375 * 2 ^ 455))⟩
def q11EdgeS005G000082F02AtanValue : QI := ⟨((1446079139811 : Rat) / 1099511627776), ((1446079139813 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f97a99e1a7278dee : q11EdgeS005G000082F02AtanSeries.lo = N3.frac (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293) (((455 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c35a9b2e5cf70c0c : q11EdgeS005G000082F02AtanSeries.hi = N3.frac (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643) (((455 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanSeries_exact : atser q11EdgeS005G000082F02AtanRatio = q11EdgeS005G000082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082F02AtanRatio q11EdgeS005G000082F02AtanDown q11EdgeS005G000082F02AtanUp q11EdgeS005G000082F02AtanH0 q11EdgeS005G000082F02AtanP6 q11EdgeS005G000082F02AtanSeries
    q11EdgeS005G000082F02AtanDown_exact q11EdgeS005G000082F02AtanUp_exact q11EdgeS005G000082F02AtanH0_exact q11EdgeS005G000082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F02AtanDown = N3.frac (364788633) (34359738368) := by simp only [q11EdgeS005G000082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082F02AtanUp = N3.frac (11673236257) (1099511627776) := by simp only [q11EdgeS005G000082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082F02AtanH0 = N3.frac (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263) (((35 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2acd6e61a02806cb
  have hBridge7 : q11EdgeS005G000082F02AtanP6 = N3.frac (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_3a56927cbd173e56
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 34359738368 ≤ (364788633 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (364788633 : Int) * (80269435785601792555708117868927276739128836009462176152047682421996760639623253818141099701265330351264263 : Int) * (((35 * 2 ^ 385 : Nat) : Int) : Int) = (29281377751910958988746340664408854458079505698772882303710674221538327444156372395331722361141288229131100321522479 : Int) * 34359738368 * ((35 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanH0) = N3.frac (29281377751910958988746340664408854458079505698772882303710674221538327444156372395331722361141288229131100321522479) (((35 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (364788633 : Int) * (5552589459796613797722232246173897327691483581962423579734005424891556052788236609224019964965498259361 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) = N3.frac (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) / (13 : Rat)) = N3.frac (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((29281377751910958988746340664408854458079505698772882303710674221538327444156372395331722361141288229131100321522479 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513 : Int) * ((35 * 2 ^ 385 : Nat) : Int)) * (((455 * 2 ^ 455 : Nat) : Int) : Int) = (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293 : Int) * ((35 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanH0) - ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) / (13 : Rat))) = N3.frac (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293) (((455 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((29281377751910958988746340664408854458079505698772882303710674221538327444156372395331722361141288229131100321522479 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (2025521518649415205300031614790295486450929341606015955018134342560774905739496671159385433784472002196178643513 : Int) * ((35 * 2 ^ 385 : Nat) : Int)) * (((455 * 2 ^ 455 : Nat) : Int) : Int) = (449401539820575011115245352049897564129570735645210043928752307700058645898313255827672188642347973008998470227968207826161529679826208203 : Int) * ((35 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanH0) + ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) / (13 : Rat))) = N3.frac (449401539820575011115245352049897564129570735645210043928752307700058645898313255827672188642347973008998470227968207826161529679826208203) (((455 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((11673236257 : Int) * 34359738368 - (364788633 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082F02AtanUp - q11EdgeS005G000082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((449401539820575011115245352049897564129570735645210043928752307700058645898313255827672188642347973008998470227968207826161529679826208203 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 455 : Nat) : Int)) * (((455 * 2 ^ 455 : Nat) : Int) : Int) = (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643 : Int) * ((455 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanH0) + ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F02AtanUp - q11EdgeS005G000082F02AtanDown)) = N3.frac (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643) (((455 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082F02AtanSeries.lo = N3.frac (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f97a99e1a7278dee
  have hBridge52 : q11EdgeS005G000082F02AtanSeries.hi = N3.frac (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c35a9b2e5cf70c0c
  have hInt53 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293 : Int) * ((455 * 2 ^ 455 : Nat) : Int) = (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293 : Int) * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanH0) - ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) / (13 : Rat))) = q11EdgeS005G000082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643 : Int) * ((455 * 2 ^ 455 : Nat) : Int) = (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643 : Int) * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanH0) + ((q11EdgeS005G000082F02AtanDown * q11EdgeS005G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G000082F02AtanUp - q11EdgeS005G000082F02AtanDown)) = q11EdgeS005G000082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_452491a49df98ef8 : q11EdgeS005G000082F02AtanShifted.lo = N3.frac (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b25f50d1a009f90 : q11EdgeS005G000082F02AtanShifted.hi = N3.frac (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanShifted_exact : atanS q11EdgeS005G000082F02AtanReduced = q11EdgeS005G000082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082F02AtanReduced q11EdgeS005G000082F02AtanRatio q11EdgeS005G000082F02AtanIndex q11EdgeS005G000082F02AtanSeries q11EdgeS005G000082F02AtanShifted
    q11EdgeS005G000082F02AtanIndex_exact q11EdgeS005G000082F02AtanRatio_exact q11EdgeS005G000082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082F02AtanSeries.lo = N3.frac (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f97a99e1a7278dee
  have hBridge9 : q11EdgeS005G000082F02AtanSeries.hi = N3.frac (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c35a9b2e5cf70c0c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 455 : Nat) : Int) + (449401539820575011115245210263391258670506364642997008608068256135004733477196404558268209388104571244231489070987842913121375947321162293 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093 : Int) * 1000000000000000000000 * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G000082F02AtanSeries.lo) = N3.frac (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 455 : Nat) : Int) + (449401539859074910737589430452857111669399321004816332664592045911196591735094649109274961423206992625007488417491920014498890067466077643 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331 : Int) * 1000000000000000000000 * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G000082F02AtanSeries.hi) = N3.frac (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082F02AtanShifted.lo = N3.frac (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_452491a49df98ef8
  have hBridge21 : q11EdgeS005G000082F02AtanShifted.hi = N3.frac (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1b25f50d1a009f90
  have hInt22 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G000082F02AtanSeries.lo) = q11EdgeS005G000082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G000082F02AtanSeries.hi) = q11EdgeS005G000082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0da60034bbb361ca : q11EdgeS005G000082F02AtanPositive.lo = N3.frac (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ad7687d3a738347 : q11EdgeS005G000082F02AtanPositive.hi = N3.frac (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082F02AtanPositive_exact : atanP q11EdgeS005G000082F02AtanMagnitude = q11EdgeS005G000082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082F02AtanMagnitude q11EdgeS005G000082F02AtanReduced q11EdgeS005G000082F02AtanShifted q11EdgeS005G000082F02AtanPositive
    q11EdgeS005G000082F02AtanReduced_exact q11EdgeS005G000082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F02AtanMagnitude = N3.frac (1878892173829600928461) (490973901787500000000) := by simp only [q11EdgeS005G000082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 490973901787500000000 < (1878892173829600928461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082F02AtanShifted.lo = N3.frac (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_452491a49df98ef8
  have hBridge24 : q11EdgeS005G000082F02AtanShifted.hi = N3.frac (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1b25f50d1a009f90
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) - (1031838866810678910689660558494156514391769355458739061269357362902554601395020422667673041004394447194601363510967310722119715100013993118258904907386331 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F02AtanShifted.hi) = N3.frac (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) - (1031838866807007274136181707672144743799072384184876785934232781044010188217579185890217938435334025108857389499198659025161637417819970009233129913709093 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F02AtanShifted.lo) = N3.frac (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082F02AtanPositive.lo = N3.frac (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0da60034bbb361ca
  have hBridge46 : q11EdgeS005G000082F02AtanPositive.hi = N3.frac (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0ad7687d3a738347
  have hInt47 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082F02AtanShifted.hi) = q11EdgeS005G000082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082F02AtanShifted.lo) = q11EdgeS005G000082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082F02AtanValue_exact : atanI q11EdgeS005G000082F02AtanArgument = q11EdgeS005G000082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082F02AtanArgument q11EdgeS005G000082F02AtanMagnitude q11EdgeS005G000082F02AtanPositive q11EdgeS005G000082F02AtanValue
    q11EdgeS005G000082F02AtanMagnitude_exact q11EdgeS005G000082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F02AtanArgument = N3.frac (1878892173829600928461) (490973901787500000000) := by simp only [q11EdgeS005G000082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (490973901787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 490973901787500000000 ≤ (1878892173829600928461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082F02AtanPositive.lo = N3.frac (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0da60034bbb361ca
  have hBridge10 : q11EdgeS005G000082F02AtanPositive.hi = N3.frac (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0ad7687d3a738347
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1446079139811 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) ≤ (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1164228706513598237892277441882221924763663124691125944010378370897065943997017200319814741947107995713518629132541106984715523229889186738837207346315264 rfl
  have hInt13 : (5309477017278697166688874628790617056060846335918757025204094249631656934695762524907526714250768353820241240286587607380968706494317296798499476778250789 : Int) * 1099511627776 < ((1446079139811 : Int)+1) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2872778368126308197653893610230107947439789257056062989437839898477822680167973706826387993340519229996282974027262493598270850561854813261162792653684735 rfl
  have hBridge14 : (rdn q11EdgeS005G000082F02AtanPositive.lo) = N3.frac (1446079139811) 1099511627776 := root129_rdn_cert (1446079139811 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1446079139813 : Int)-1) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) < (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1164228737584766645148901195156570041350425084037301838110466483880614901434949983310047354596259881133521466488292754823986918748560819671753422035484671 rfl
  have hInt17 : (5309477017282368803262538514985828358831274162453180949900236093398937292540444853031856259940653730441716227974794395206475792192310337910440183640886747 : Int) * 1099511627776 ≤ (1446079139813 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2872778337055139790397269856955759830853027297709887095337751785494273722730040923836155380691367344576280136671510845758999455043183180328246577964515328 rfl
  have hBridge18 : (rup q11EdgeS005G000082F02AtanPositive.hi) = N3.frac (1446079139813) 1099511627776 := root129_rup_cert (1446079139813 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082F02AtanValue.lo = N3.frac (1446079139811) (1099511627776) := by simp only [q11EdgeS005G000082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082F02AtanValue.hi = N3.frac (1446079139813) (1099511627776) := by simp only [q11EdgeS005G000082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446079139811 : Int) * 1099511627776 = (1446079139811 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082F02AtanPositive.lo) = q11EdgeS005G000082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1446079139813 : Int) * 1099511627776 = (1446079139813 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082F02AtanPositive.hi) = q11EdgeS005G000082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082F02 : EV := ⟨⟨((1763817224491 : Rat) / 549755813888), ((1763817224495 : Rat) / 549755813888)⟩, ⟨((3169056088603 : Rat) / 2199023255552), ((3169056088605 : Rat) / 2199023255552)⟩, ⟨((1446079139811 : Rat) / 1099511627776), ((1446079139813 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G000082F02AtU_exact : edge q11EdgeS005G000082F02U q11EdgeS005G000082Y = q11EdgeS005G000082F02 := by
  refine q11Edge082_exact q11EdgeS005G000082F02U q11EdgeS005G000082Y q11EdgeS005G000082F02LogArgument q11EdgeS005G000082F02AtanArgument q11EdgeS005G000082F02LogValue q11EdgeS005G000082F02AtanValue q11EdgeS005G000082F02
    q11EdgeS005G000082F02LogArgument_exact q11EdgeS005G000082F02AtanArgument_exact q11EdgeS005G000082F02LogValue_exact q11EdgeS005G000082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082F02U = N3.frac (1878892173829600928461) (459594294761086445000) := by simp only [q11EdgeS005G000082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (1878892173829600928461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082F02LogValue.lo = N3.frac (3169056088603) (1099511627776) := by simp only [q11EdgeS005G000082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082F02LogValue.hi = N3.frac (3169056088605) (1099511627776) := by simp only [q11EdgeS005G000082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3169056088603 : Int) * (2199023255552 : Int) = (3169056088603 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) = N3.frac (3169056088603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3169056088605 : Int) * (2199023255552 : Int) = (3169056088605 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) = N3.frac (3169056088605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082F02AtanValue.lo = N3.frac (1446079139811) (1099511627776) := by simp only [q11EdgeS005G000082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082F02AtanValue.hi = N3.frac (1446079139813) (1099511627776) := by simp only [q11EdgeS005G000082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3169056088603 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (970032833051 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) - (1 : Rat)) = N3.frac (970032833051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1878892173829600928461 : Int) * (970032833051 : Int) * (1010658542298649812328398192640000 : Int) = (1822587098377279748759763807364511 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) - (1 : Rat))) = N3.frac (1822587098377279748759763807364511) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (1446079139811 : Int) * (3158307944683280663526244352 : Int) = (4437419484790739970701015625 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.lo) = N3.frac (4437419484790739970701015625) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1822587098377279748759763807364511 : Int) * 3158307944683280663526244352 + (4437419484790739970701015625 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (3242561333510316539384088807364511 : Int) * 1010658542298649812328398192640000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.lo)) = N3.frac (3242561333510316539384088807364511) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3169056088605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (970032833053 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) - (1 : Rat)) = N3.frac (970032833053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1878892173829600928461 : Int) * (970032833053 : Int) * (1010658542298649812328398192640000 : Int) = (1822587098381037533107423009221433 : Int) * 459594294761086445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) - (1 : Rat))) = N3.frac (1822587098381037533107423009221433) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (1446079139813 : Int) * (3158307944683280663526244352 : Int) = (4437419484796877144473359375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.hi) = N3.frac (4437419484796877144473359375) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010658542298649812328398192640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1822587098381037533107423009221433 : Int) * 3158307944683280663526244352 + (4437419484796877144473359375 : Int) * 1010658542298649812328398192640000) * (1010658542298649812328398192640000 : Int) = (3242561333516038219338898009221433 : Int) * 1010658542298649812328398192640000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.hi)) = N3.frac (3242561333516038219338898009221433) (1010658542298649812328398192640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt79 : (3527634448982 : Int) * 1010658542298649812328398192640000 ≤ (3242561333510316539384088807364511 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3242561333510316539384088807364511 : Int) * 1099511627776 < ((3527634448982 : Int)+1) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.lo))) = N3.frac (3527634448982) 1099511627776 := root129_rdn_cert (3527634448982 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1010658542298649812328398192640000 : Nat) := by decide +kernel
  have hInt83 : ((3527634448990 : Int)-1) * 1010658542298649812328398192640000 < (3242561333516038219338898009221433 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3242561333516038219338898009221433 : Int) * 1099511627776 ≤ (3527634448990 : Int) * 1010658542298649812328398192640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.hi))) = N3.frac (3527634448990) 1099511627776 := root129_rup_cert (3527634448990 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082F02.g.lo = N3.frac (1763817224491) (549755813888) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3527634448982 : Int) * 549755813888 = (1763817224491 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.lo))) = q11EdgeS005G000082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082F02.g.hi = N3.frac (1763817224495) (549755813888) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3527634448990 : Int) * 549755813888 = (1763817224495 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082F02AtanValue.hi))) = q11EdgeS005G000082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082F02.l.lo = N3.frac (3169056088603) (2199023255552) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3169056088603 : Int) * 2199023255552 = (3169056088603 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.lo) = q11EdgeS005G000082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082F02.l.hi = N3.frac (3169056088605) (2199023255552) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3169056088605 : Int) * 2199023255552 = (3169056088605 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082F02LogValue.hi) = q11EdgeS005G000082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082F02.a.lo = N3.frac (1446079139811) (1099511627776) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1446079139811 : Int) * 1099511627776 = (1446079139811 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082F02AtanValue.lo = q11EdgeS005G000082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082F02.a.hi = N3.frac (1446079139813) (1099511627776) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1446079139813 : Int) * 1099511627776 = (1446079139813 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082F02AtanValue.hi = q11EdgeS005G000082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082F02_exact : edge (q11EdgeS005G000082X + frequencyEdge 2) q11EdgeS005G000082Y = q11EdgeS005G000082F02 := by
  rw [q11EdgeS005G000082F02U_exact]
  exact q11EdgeS005G000082F02AtU_exact

end Li2Lean.P0.Q11Data
end
