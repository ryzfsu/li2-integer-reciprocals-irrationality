/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G038.Coordinates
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

def q11EdgeS005G038082E0U : Rat := ((-135388489290472022387639 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082E0LogArgument : Rat := ((24370031626631926047009759389907052422379994321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082E0AtanArgument : Rat := ((-135388489290472022387639 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082E0U_exact : q11EdgeS005G038082X = q11EdgeS005G038082E0U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0U = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135388489290472022387639 : Int) * 922664708991158604445000 = (-135388489290472022387639 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082X = q11EdgeS005G038082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G038082E0LogArgument_exact : q11EdgeS005G038082E0U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082E0LogArgument := by
  have hBridge1 : q11EdgeS005G038082E0U = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135388489290472022387639 : Int) * (-135388489290472022387639 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (18330043032356257500047228764907052422379994321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0U * q11EdgeS005G038082E0U) = N3.frac (18330043032356257500047228764907052422379994321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0U ^ 2) = (q11EdgeS005G038082E0U * q11EdgeS005G038082E0U) := pow_two q11EdgeS005G038082E0U
  have hBridge8 : (q11EdgeS005G038082E0U ^ 2) = N3.frac (18330043032356257500047228764907052422379994321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((18330043032356257500047228764907052422379994321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (24370031626631926047009759389907052422379994321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082E0U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (24370031626631926047009759389907052422379994321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082E0LogArgument = N3.frac (24370031626631926047009759389907052422379994321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24370031626631926047009759389907052422379994321 : Int) * 851310165217739393686262233285359973758025000000 = (24370031626631926047009759389907052422379994321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082E0U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082E0AtanArgument_exact : q11EdgeS005G038082E0U / q11EdgeS005G038082Y = q11EdgeS005G038082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G038082E0U = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135388489290472022387639 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-135388489290472022387639 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0U / q11EdgeS005G038082Y) = N3.frac (-135388489290472022387639) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082E0AtanArgument = N3.frac (-135388489290472022387639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-135388489290472022387639 : Int) * 77717363531425000000000 = (-135388489290472022387639 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082E0U / q11EdgeS005G038082Y) = q11EdgeS005G038082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082E0LogK : Int := -5
def q11EdgeS005G038082E0LogDown : Rat := ((1007205476453 : Rat) / 1099511627776)
def q11EdgeS005G038082E0LogUp : Rat := ((503602738227 : Rat) / 549755813888)
def q11EdgeS005G038082E0LogY : Rat := ((-92306151323 : Rat) / 2106717104229)
theorem q11EdgeS005G038082E0LogK_exact : logRed q11EdgeS005G038082E0LogArgument = q11EdgeS005G038082E0LogK := by
  have hBridge1 : q11EdgeS005G038082E0LogArgument = N3.frac (24370031626631926047009759389907052422379994321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-97707810972197799839236735859860936174642739919 : Int) * 24370031626631926047009759389907052422379994321 + (2797032786460866559152232195338292936178915164 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082E0LogArgument.num = (24370031626631926047009759389907052422379994321 : Int) ∧ q11EdgeS005G038082E0LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (-97707810972197799839236735859860936174642739919) (2797032786460866559152232195338292936178915164) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 24370031626631926047009759389907052422379994321 := by decide +kernel
  have hInt6 : (24370031626631926047009759389907052422379994321 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 24370031626631926047009759389907052422379994321 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hInt11 : (-5 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge13]
  have hBridge16 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge15
  have hBridge17 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge16.trans hBridge14
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24370031626631926047009759389907052422379994321 : Int) * 32 * (26603442663054356052695694790167499179938281250 : Int) = (24370031626631926047009759389907052422379994321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082E0LogArgument / pow2z (-5 : Int)) = N3.frac (24370031626631926047009759389907052422379994321) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (26603442663054356052695694790167499179938281250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (24370031626631926047009759389907052422379994321 : Int) * 3 ≤ (4 : Int) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082E0LogArgument / pow2z (-5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (26603442663054356052695694790167499179938281250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 26603442663054356052695694790167499179938281250 ≤ (24370031626631926047009759389907052422379994321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082E0LogArgument / pow2z (-5 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (154 : Int) - 159 = -5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082E0LogArgument.den : Int) = -5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24370031626631926047009759389907052422379994321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = -5
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G038082E0LogArgument (-5) he hBridge43 hBridge47
theorem q11EdgeS005G038082E0LogDown_exact : rdn (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK) = q11EdgeS005G038082E0LogDown := by
  have hInt1 : (-5 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge3]
  have hBridge6 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge5
  have hBridge7 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G038082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeS005G038082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G038082E0LogK = N3.frac (1) (32) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082E0LogArgument = N3.frac (24370031626631926047009759389907052422379994321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (24370031626631926047009759389907052422379994321 : Int) * 32 * (26603442663054356052695694790167499179938281250 : Int) = (24370031626631926047009759389907052422379994321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK) = N3.frac (24370031626631926047009759389907052422379994321) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (26603442663054356052695694790167499179938281250 : Nat) := by decide +kernel
  have hInt18 : (1007205476453 : Int) * 26603442663054356052695694790167499179938281250 ≤ (24370031626631926047009759389907052422379994321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (24370031626631926047009759389907052422379994321 : Int) * 1099511627776 < ((1007205476453 : Int)+1) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK)) = N3.frac (1007205476453) 1099511627776 := root129_rdn_cert (1007205476453 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082E0LogDown = N3.frac (1007205476453) (1099511627776) := by simp only [q11EdgeS005G038082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1007205476453 : Int) * 1099511627776 = (1007205476453 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK)) = q11EdgeS005G038082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G038082E0LogUp_exact : rup (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK) = q11EdgeS005G038082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (32 : Int) = (1 : Int) * 1 * (32 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (32 : Rat)) = N3.frac (1) (32) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-5 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-5 : Int)).toNat = 5 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 5 = 32 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 5 = 32 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-5 : Int) = ((1 : Rat) / (32 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G038082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeS005G038082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G038082E0LogK = N3.frac (1) (32) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G038082E0LogArgument = N3.frac (24370031626631926047009759389907052422379994321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24370031626631926047009759389907052422379994321 : Int) * 32 * (26603442663054356052695694790167499179938281250 : Int) = (24370031626631926047009759389907052422379994321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK) = N3.frac (24370031626631926047009759389907052422379994321) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (26603442663054356052695694790167499179938281250 : Nat) := by decide +kernel
  have hInt25 : ((1007205476454 : Int)-1) * 26603442663054356052695694790167499179938281250 < (24370031626631926047009759389907052422379994321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (24370031626631926047009759389907052422379994321 : Int) * 1099511627776 ≤ (1007205476454 : Int) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK)) = N3.frac (1007205476454) 1099511627776 := root129_rup_cert (1007205476454 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G038082E0LogUp = N3.frac (503602738227) (549755813888) := by simp only [q11EdgeS005G038082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1007205476454 : Int) * 549755813888 = (503602738227 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G038082E0LogArgument / pow2z q11EdgeS005G038082E0LogK)) = q11EdgeS005G038082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G038082E0LogY_exact : logCoordinate q11EdgeS005G038082E0LogDown = q11EdgeS005G038082E0LogY := by
  have hBridge1 : q11EdgeS005G038082E0LogDown = N3.frac (1007205476453) (1099511627776) := by simp only [q11EdgeS005G038082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1007205476453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-92306151323 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082E0LogDown - (1 : Rat)) = N3.frac (-92306151323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1007205476453 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2106717104229 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082E0LogDown + (1 : Rat)) = N3.frac (2106717104229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-92306151323 : Int) * 1099511627776 * (2106717104229 : Int) = (-92306151323 : Int) * 1099511627776 * (2106717104229 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082E0LogDown - (1 : Rat)) / (q11EdgeS005G038082E0LogDown + (1 : Rat))) = N3.frac (-92306151323) (2106717104229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082E0LogDown = ((q11EdgeS005G038082E0LogDown - (1 : Rat)) / (q11EdgeS005G038082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082E0LogDown = N3.frac (-92306151323) (2106717104229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-92306151323 : Int) * 2106717104229 = (-92306151323 : Int) * 2106717104229 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082E0LogDown = q11EdgeS005G038082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082E0LogH0 : Rat := ((221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804 : Rat) / 221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795)
def q11EdgeS005G038082E0LogH1 : Rat := ((16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921 : Rat) / 49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995)
def q11EdgeS005G038082E0LogH2 : Rat := ((2246998650137601296232587386402808433600959907634960985515952011862989976864 : Rat) / 11219585238514639727356760977381427393090066704114286232917899763132658192195)
def q11EdgeS005G038082E0LogH3 : Rat := ((72334472230514447711441138583522636605294761654765 : Rat) / 505585203677069187919027532487484754354222655383679)
def q11EdgeS005G038082E0LogH4 : Rat := ((1811018902218882848828956 : Rat) / 16273608843253751915509617)
def q11EdgeS005G038082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082E0LogP1 : Rat := ((8520425572064574650329 : Rat) / 4438256957251023249684441)
def q11EdgeS005G038082E0LogP2 : Rat := ((72597651929091934187936509511841112619808241 : Rat) / 19698124818587111217624449317694211208606077482481)
def q11EdgeS005G038082E0LogP3 : Rat := ((618562889968478014781862853509792533438525972685169278281607561289 : Rat) / 87425339520893296576805929693881252413688831460630801814944673478955778121)
def q11EdgeS005G038082E0LogP4 : Rat := ((5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081 : Rat) / 388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361)
def q11EdgeS005G038082E0LogP5 : Rat := ((44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649 : Rat) / 1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201)
def q11EdgeS005G038082E0LogP6 : Rat := ((382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521 : Rat) / 7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641)
theorem q11EdgeS005G038082E0LogH6_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 6 0 = q11EdgeS005G038082E0LogH6 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082E0LogH5_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 5 1 = q11EdgeS005G038082E0LogH5 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8520425572064574650329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4438256957251023249684441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH6)) = q11EdgeS005G038082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 5 0 q11EdgeS005G038082E0LogH6 q11EdgeS005G038082E0LogH5 q11EdgeS005G038082E0LogH6_exact hBridge32
theorem q11EdgeS005G038082E0LogH4_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 4 2 = q11EdgeS005G038082E0LogH4 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH4 = N3.frac (1811018902218882848828956) (16273608843253751915509617) := by simp only [q11EdgeS005G038082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48820826529761255746528851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8520425572064574650329 : Int) * (1 : Int) * (48820826529761255746528851 : Int) = (8520425572064574650329 : Int) * 4438256957251023249684441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH5) = N3.frac (8520425572064574650329) (48820826529761255746528851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48820826529761255746528851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16273608843253751915509617 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48820826529761255746528851 + (8520425572064574650329 : Int) * 9) * (16273608843253751915509617 : Int) = (1811018902218882848828956 : Int) * 9 * 48820826529761255746528851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH5)) = N3.frac (1811018902218882848828956) (16273608843253751915509617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16273608843253751915509617 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16273608843253751915509617 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1811018902218882848828956 : Int) * 16273608843253751915509617 = (1811018902218882848828956 : Int) * 16273608843253751915509617 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH5)) = q11EdgeS005G038082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 4 1 q11EdgeS005G038082E0LogH5 q11EdgeS005G038082E0LogH4 q11EdgeS005G038082E0LogH5_exact hBridge32
theorem q11EdgeS005G038082E0LogH3_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 3 3 = q11EdgeS005G038082E0LogH3 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH3 = N3.frac (72334472230514447711441138583522636605294761654765) (505585203677069187919027532487484754354222655383679) := by simp only [q11EdgeS005G038082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E0LogH4 = N3.frac (1811018902218882848828956) (16273608843253751915509617) := by simp only [q11EdgeS005G038082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16273608843253751915509617 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72226457668152741131289647498212107764888950769097 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8520425572064574650329 : Int) * (1811018902218882848828956 : Int) * (72226457668152741131289647498212107764888950769097 : Int) = (15430651765958082878784440758646977200830126524 : Int) * 4438256957251023249684441 * 16273608843253751915509617 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH4) = N3.frac (15430651765958082878784440758646977200830126524) (72226457668152741131289647498212107764888950769097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72226457668152741131289647498212107764888950769097 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (505585203677069187919027532487484754354222655383679 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72226457668152741131289647498212107764888950769097 + (15430651765958082878784440758646977200830126524 : Int) * 7) * (505585203677069187919027532487484754354222655383679 : Int) = (72334472230514447711441138583522636605294761654765 : Int) * 7 * 72226457668152741131289647498212107764888950769097 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH4)) = N3.frac (72334472230514447711441138583522636605294761654765) (505585203677069187919027532487484754354222655383679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505585203677069187919027532487484754354222655383679 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (505585203677069187919027532487484754354222655383679 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72334472230514447711441138583522636605294761654765 : Int) * 505585203677069187919027532487484754354222655383679 = (72334472230514447711441138583522636605294761654765 : Int) * 505585203677069187919027532487484754354222655383679 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH4)) = q11EdgeS005G038082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 3 2 q11EdgeS005G038082E0LogH4 q11EdgeS005G038082E0LogH3 q11EdgeS005G038082E0LogH4_exact hBridge32
theorem q11EdgeS005G038082E0LogH2_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 2 4 = q11EdgeS005G038082E0LogH2 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH2 = N3.frac (2246998650137601296232587386402808433600959907634960985515952011862989976864) (11219585238514639727356760977381427393090066704114286232917899763132658192195) := by simp only [q11EdgeS005G038082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E0LogH3 = N3.frac (72334472230514447711441138583522636605294761654765) (505585203677069187919027532487484754354222655383679) := by simp only [q11EdgeS005G038082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (505585203677069187919027532487484754354222655383679 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2243917047702927945471352195476285478618013340822857246583579952626531638439 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8520425572064574650329 : Int) * (72334472230514447711441138583522636605294761654765 : Int) * (2243917047702927945471352195476285478618013340822857246583579952626531638439 : Int) = (616320486934670152247038185304590996589313362420747786474411847291667685 : Int) * 4438256957251023249684441 * 505585203677069187919027532487484754354222655383679 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH3) = N3.frac (616320486934670152247038185304590996589313362420747786474411847291667685) (2243917047702927945471352195476285478618013340822857246583579952626531638439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2243917047702927945471352195476285478618013340822857246583579952626531638439 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11219585238514639727356760977381427393090066704114286232917899763132658192195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2243917047702927945471352195476285478618013340822857246583579952626531638439 + (616320486934670152247038185304590996589313362420747786474411847291667685 : Int) * 5) * (11219585238514639727356760977381427393090066704114286232917899763132658192195 : Int) = (2246998650137601296232587386402808433600959907634960985515952011862989976864 : Int) * 5 * 2243917047702927945471352195476285478618013340822857246583579952626531638439 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH3)) = N3.frac (2246998650137601296232587386402808433600959907634960985515952011862989976864) (11219585238514639727356760977381427393090066704114286232917899763132658192195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11219585238514639727356760977381427393090066704114286232917899763132658192195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11219585238514639727356760977381427393090066704114286232917899763132658192195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2246998650137601296232587386402808433600959907634960985515952011862989976864 : Int) * 11219585238514639727356760977381427393090066704114286232917899763132658192195 = (2246998650137601296232587386402808433600959907634960985515952011862989976864 : Int) * 11219585238514639727356760977381427393090066704114286232917899763132658192195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH3)) = q11EdgeS005G038082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 2 3 q11EdgeS005G038082E0LogH3 q11EdgeS005G038082E0LogH2 q11EdgeS005G038082E0LogH3_exact hBridge32
theorem q11EdgeS005G038082E0LogH1_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 1 5 = q11EdgeS005G038082E0LogH1 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH1 = N3.frac (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921) (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995) := by simp only [q11EdgeS005G038082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E0LogH2 = N3.frac (2246998650137601296232587386402808433600959907634960985515952011862989976864) (11219585238514639727356760977381427393090066704114286232917899763132658192195) := by simp only [q11EdgeS005G038082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11219585238514639727356760977381427393090066704114286232917899763132658192195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8520425572064574650329 : Int) * (2246998650137601296232587386402808433600959907634960985515952011862989976864 : Int) * (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) = (19145384759026998555282855438270170545802780204503033822566714878817516994069310603820424599988256 : Int) * 4438256957251023249684441 * 11219585238514639727356760977381427393090066704114286232917899763132658192195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH2) = N3.frac (19145384759026998555282855438270170545802780204503033822566714878817516994069310603820424599988256) (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 + (19145384759026998555282855438270170545802780204503033822566714878817516994069310603820424599988256 : Int) * 3) * (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) = (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921 : Int) * 3 * 49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH2)) = N3.frac (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921) (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921 : Int) * 49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 = (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921 : Int) * 49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH2)) = q11EdgeS005G038082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 1 4 q11EdgeS005G038082E0LogH2 q11EdgeS005G038082E0LogH1 q11EdgeS005G038082E0LogH2_exact hBridge32
theorem q11EdgeS005G038082E0LogH0_exact : hsum (q11EdgeS005G038082E0LogY ^ 2) 0 6 = q11EdgeS005G038082E0LogH0 := by
  have hBridge1 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge8 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E0LogH0 = N3.frac (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804) (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795) := by simp only [q11EdgeS005G038082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E0LogH1 = N3.frac (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921) (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995) := by simp only [q11EdgeS005G038082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8520425572064574650329 : Int) * (16617612798861853952879701711274605711300086958111263579284113106907444339579053430538665440359700921 : Int) * (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) = (141589133038090109451234712728660184397385890864419452461471934885343183160139452577911318463123278816485896302956594253009 : Int) * 4438256957251023249684441 * 49795402242308480862973256567509006622262852533720281636384639176085880467754952359804535047279137995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH1) = N3.frac (141589133038090109451234712728660184397385890864419452461471934885343183160139452577911318463123278816485896302956594253009) (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 + (141589133038090109451234712728660184397385890864419452461471934885343183160139452577911318463123278816485896302956594253009 : Int) * 1) * (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) = (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804 : Int) * 1 * 221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH1)) = N3.frac (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804) (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804 : Int) * 221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 = (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804 : Int) * 221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082E0LogY ^ 2) * q11EdgeS005G038082E0LogH1)) = q11EdgeS005G038082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 0 5 q11EdgeS005G038082E0LogH1 q11EdgeS005G038082E0LogH0 q11EdgeS005G038082E0LogH1_exact hBridge32
theorem q11EdgeS005G038082E0LogP0_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082E0LogP0 := by
  have hBridge1 : q11EdgeS005G038082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082E0LogP1_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082E0LogP1 := by
  have hBridge1 : q11EdgeS005G038082E0LogP1 = N3.frac (8520425572064574650329) (4438256957251023249684441) := by simp only [q11EdgeS005G038082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge10 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8520425572064574650329 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 1 * 4438256957251023249684441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E0LogP0 * (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8520425572064574650329 : Int) * 4438256957251023249684441 = (8520425572064574650329 : Int) * 4438256957251023249684441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E0LogP0 * (q11EdgeS005G038082E0LogY ^ 2)) = q11EdgeS005G038082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 0 q11EdgeS005G038082E0LogP0 q11EdgeS005G038082E0LogP1 q11EdgeS005G038082E0LogP0_exact hBridge19
theorem q11EdgeS005G038082E0LogP2_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082E0LogP2 := by
  have hBridge1 : q11EdgeS005G038082E0LogP2 = N3.frac (72597651929091934187936509511841112619808241) (19698124818587111217624449317694211208606077482481) := by simp only [q11EdgeS005G038082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0LogP1 = N3.frac (8520425572064574650329) (4438256957251023249684441) := by simp only [q11EdgeS005G038082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge10 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge9.trans hBridge8
  have hInt11 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19698124818587111217624449317694211208606077482481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8520425572064574650329 : Int) * (8520425572064574650329 : Int) * (19698124818587111217624449317694211208606077482481 : Int) = (72597651929091934187936509511841112619808241 : Int) * 4438256957251023249684441 * 4438256957251023249684441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E0LogP1 * (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (72597651929091934187936509511841112619808241) (19698124818587111217624449317694211208606077482481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19698124818587111217624449317694211208606077482481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19698124818587111217624449317694211208606077482481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72597651929091934187936509511841112619808241 : Int) * 19698124818587111217624449317694211208606077482481 = (72597651929091934187936509511841112619808241 : Int) * 19698124818587111217624449317694211208606077482481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E0LogP1 * (q11EdgeS005G038082E0LogY ^ 2)) = q11EdgeS005G038082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 1 q11EdgeS005G038082E0LogP1 q11EdgeS005G038082E0LogP2 q11EdgeS005G038082E0LogP1_exact hBridge19
theorem q11EdgeS005G038082E0LogP3_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082E0LogP3 := by
  have hBridge1 : q11EdgeS005G038082E0LogP3 = N3.frac (618562889968478014781862853509792533438525972685169278281607561289) (87425339520893296576805929693881252413688831460630801814944673478955778121) := by simp only [q11EdgeS005G038082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0LogP2 = N3.frac (72597651929091934187936509511841112619808241) (19698124818587111217624449317694211208606077482481) := by simp only [q11EdgeS005G038082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge10 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge9.trans hBridge8
  have hInt11 : (19698124818587111217624449317694211208606077482481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (87425339520893296576805929693881252413688831460630801814944673478955778121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (72597651929091934187936509511841112619808241 : Int) * (8520425572064574650329 : Int) * (87425339520893296576805929693881252413688831460630801814944673478955778121 : Int) = (618562889968478014781862853509792533438525972685169278281607561289 : Int) * 19698124818587111217624449317694211208606077482481 * 4438256957251023249684441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E0LogP2 * (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (618562889968478014781862853509792533438525972685169278281607561289) (87425339520893296576805929693881252413688831460630801814944673478955778121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87425339520893296576805929693881252413688831460630801814944673478955778121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (87425339520893296576805929693881252413688831460630801814944673478955778121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (618562889968478014781862853509792533438525972685169278281607561289 : Int) * 87425339520893296576805929693881252413688831460630801814944673478955778121 = (618562889968478014781862853509792533438525972685169278281607561289 : Int) * 87425339520893296576805929693881252413688831460630801814944673478955778121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E0LogP2 * (q11EdgeS005G038082E0LogY ^ 2)) = q11EdgeS005G038082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 2 q11EdgeS005G038082E0LogP2 q11EdgeS005G038082E0LogP3 q11EdgeS005G038082E0LogP2_exact hBridge19
theorem q11EdgeS005G038082E0LogP4_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082E0LogP4 := by
  have hBridge1 : q11EdgeS005G038082E0LogP4 = N3.frac (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081) (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361) := by simp only [q11EdgeS005G038082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0LogP3 = N3.frac (618562889968478014781862853509792533438525972685169278281607561289) (87425339520893296576805929693881252413688831460630801814944673478955778121) := by simp only [q11EdgeS005G038082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge10 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge9.trans hBridge8
  have hInt11 : (87425339520893296576805929693881252413688831460630801814944673478955778121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (618562889968478014781862853509792533438525972685169278281607561289 : Int) * (8520425572064574650329 : Int) * (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 : Int) = (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081 : Int) * 87425339520893296576805929693881252413688831460630801814944673478955778121 * 4438256957251023249684441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E0LogP3 * (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081) (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081 : Int) * 388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 = (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081 : Int) * 388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E0LogP3 * (q11EdgeS005G038082E0LogY ^ 2)) = q11EdgeS005G038082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 3 q11EdgeS005G038082E0LogP3 q11EdgeS005G038082E0LogP4 q11EdgeS005G038082E0LogP3_exact hBridge19
theorem q11EdgeS005G038082E0LogP5_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082E0LogP5 := by
  have hBridge1 : q11EdgeS005G038082E0LogP5 = N3.frac (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649) (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201) := by simp only [q11EdgeS005G038082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0LogP4 = N3.frac (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081) (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361) := by simp only [q11EdgeS005G038082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge10 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge9.trans hBridge8
  have hInt11 : (388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5270419065617585833393388428478589141300910790877017678522722693824560984570239611514081 : Int) * (8520425572064574650329 : Int) * (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 : Int) = (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649 : Int) * 388016121368637513217973427798771480173476772990028168595204980592876990657830797608866506861915361 * 4438256957251023249684441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E0LogP4 * (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649) (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649 : Int) * 1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 = (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649 : Int) * 1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E0LogP4 * (q11EdgeS005G038082E0LogY ^ 2)) = q11EdgeS005G038082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 4 q11EdgeS005G038082E0LogP4 q11EdgeS005G038082E0LogP5 q11EdgeS005G038082E0LogP4_exact hBridge19
theorem q11EdgeS005G038082E0LogP6_exact : (q11EdgeS005G038082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082E0LogP6 := by
  have hBridge1 : q11EdgeS005G038082E0LogP6 = N3.frac (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521) (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641) := by simp only [q11EdgeS005G038082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E0LogP5 = N3.frac (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649) (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201) := by simp only [q11EdgeS005G038082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge10 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge9.trans hBridge8
  have hInt11 : (1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44906213382184759775999508813362386083291281368742048421671187883360472045840520969362480577732598582834782649 : Int) * (8520425572064574650329 : Int) * (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 : Int) = (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521 : Int) * 1722115250189912872366757880765962481159258340658606384737044353421742278223218164590651393435059560009385466104304100598201 * 4438256957251023249684441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E0LogP5 * (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521) (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521 : Int) * 7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 = (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521 : Int) * 7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E0LogP5 * (q11EdgeS005G038082E0LogY ^ 2)) = q11EdgeS005G038082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0LogY ^ 2) 5 q11EdgeS005G038082E0LogP5 q11EdgeS005G038082E0LogP6 q11EdgeS005G038082E0LogP5_exact hBridge19
def q11EdgeS005G038082E0LogPositive : QI := ⟨((-1953514606135 : Rat) / 549755813888), ((-976757303067 : Rat) / 274877906944)⟩
theorem q11EdgeS005G038082E0LogPositive_exact : logPos q11EdgeS005G038082E0LogArgument q11EdgeS005G038082E0LogK = q11EdgeS005G038082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082E0LogArgument q11EdgeS005G038082E0LogK q11EdgeS005G038082E0LogDown q11EdgeS005G038082E0LogUp q11EdgeS005G038082E0LogY q11EdgeS005G038082E0LogH0 q11EdgeS005G038082E0LogP6 q11EdgeS005G038082E0LogPositive
    q11EdgeS005G038082E0LogDown_exact q11EdgeS005G038082E0LogUp_exact q11EdgeS005G038082E0LogY_exact q11EdgeS005G038082E0LogH0_exact q11EdgeS005G038082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E0LogDown = N3.frac (1007205476453) (1099511627776) := by simp only [q11EdgeS005G038082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082E0LogUp = N3.frac (503602738227) (549755813888) := by simp only [q11EdgeS005G038082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082E0LogY = N3.frac (-92306151323) (2106717104229) := by simp only [q11EdgeS005G038082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082E0LogH0 = N3.frac (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804) (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795) := by simp only [q11EdgeS005G038082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082E0LogP6 = N3.frac (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521) (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641) := by simp only [q11EdgeS005G038082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1007205476453 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2106717104229 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-92306151323 : Int) * 1 < (0 : Int) * 2106717104229 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082E0LogY) = N3.frac (92306151323) (2106717104229) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92306151323) (2106717104229))
  have hInt18 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-92306151323 : Int) * (221146379574076908729851829411027178599835539608718905493715497290675602221806470575044840142629100146687620713021982837688804 : Int) * (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) = (-20413171177498339425257762692982656712702166582035767500673838718423298655590223083320635841715866621203469014747036304441211689606887692 : Int) * 2106717104229 * 221004790441038818620400594698298518415438153717854486041254025355790259038646331122466928824165976867871134816719026243435795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0) = N3.frac (-20413171177498339425257762692982656712702166582035767500673838718423298655590223083320635841715866621203469014747036304441211689606887692) (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-20413171177498339425257762692982656712702166582035767500673838718423298655590223083320635841715866621203469014747036304441211689606887692 : Int) * (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) = (-40826342354996678850515525385965313425404333164071535001347677436846597311180446166641271683431733242406938029494072608882423379213775384 : Int) * 1 * 465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) = N3.frac (-40826342354996678850515525385965313425404333164071535001347677436846597311180446166641271683431733242406938029494072608882423379213775384) (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16102039083528467994877927169037283750283530392954936361583357343945359484647275872482059938671623777992055523426402194614405437594841990206263584702695168220789 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92306151323 : Int) * (382620048846155439450857248053420282335110585502966541207510298504429722616752795220978838952361941048555578790752577259137891341521 : Int) * (16102039083528467994877927169037283750283530392954936361583357343945359484647275872482059938671623777992055523426402194614405437594841990206263584702695168220789 : Int) = (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * 2106717104229 * 7643189990343467343439422300047769509907862396690370190653401829639168518214065006143814481635636951518049981868267372630859035956436261492582290641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) = N3.frac (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283) (16102039083528467994877927169037283750283530392954936361583357343945359484647275872482059938671623777992055523426402194614405437594841990206263584702695168220789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2106717104229 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-92306151323 : Int) * (-92306151323 : Int) * (4438256957251023249684441 : Int) = (8520425572064574650329 : Int) * 2106717104229 * 2106717104229 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) = N3.frac (8520425572064574650329) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082E0LogY ^ 2) = (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogY) := pow_two q11EdgeS005G038082E0LogY
  have hBridge39 : (q11EdgeS005G038082E0LogY ^ 2) = N3.frac (8520425572064574650329) (4438256957251023249684441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4438256957251023249684441 - (8520425572064574650329 : Int) * 1) * (4438256957251023249684441 : Int) = (4429736531678958675034112 : Int) * 1 * 4438256957251023249684441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2)) = N3.frac (4429736531678958675034112) (4438256957251023249684441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16102039083528467994877927169037283750283530392954936361583357343945359484647275872482059938671623777992055523426402194614405437594841990206263584702695168220789 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4438256957251023249684441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16071126897305105193579826244238753709193525159696477314184994945200735641620807101129329361659837996530359354001612843085918701151658044982091649327920995893248 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4429736531678958675034112 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * 4438256957251023249684441 * (16071126897305105193579826244238753709193525159696477314184994945200735641620807101129329361659837996530359354001612843085918701151658044982091649327920995893248 : Int) = (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * 16102039083528467994877927169037283750283530392954936361583357343945359484647275872482059938671623777992055523426402194614405437594841990206263584702695168220789 * (4429736531678958675034112 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))) = N3.frac (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283) (16071126897305105193579826244238753709193525159696477314184994945200735641620807101129329361659837996530359354001612843085918701151658044982091649327920995893248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16071126897305105193579826244238753709193525159696477314184994945200735641620807101129329361659837996530359354001612843085918701151658044982091649327920995893248 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * (8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 : Int) = (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * 1 * 16071126897305105193579826244238753709193525159696477314184994945200735641620807101129329361659837996530359354001612843085918701151658044982091649327920995893248 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2)))) = N3.frac (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283) (8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-5 : Rat) = N3.frac (-5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-5 : Int)
  have hBridge61 : (q11EdgeS005G038082E0LogK : Rat) = (-5 : Rat) := by simp only [q11EdgeS005G038082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G038082E0LogK : Rat) = N3.frac (-5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-5 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G038082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((503602738227 : Int) * 1099511627776 - (1007205476453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082E0LogUp - q11EdgeS005G038082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1007205476453 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1007205476453 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1007205476453 : Int) = (1 : Int) * 1099511627776 * (1007205476453 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082E0LogUp - q11EdgeS005G038082E0LogDown) / q11EdgeS005G038082E0LogDown) = N3.frac (1) (1007205476453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-40826342354996678850515525385965313425404333164071535001347677436846597311180446166641271683431733242406938029494072608882423379213775384 : Int) * 8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 - (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * 465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055) * (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) = (-24661355479740104599723895008926364080742530148956334837785220811335100457522235293891274789433829122555008711567566966545134287361681518712744340654001897002497 : Int) * 465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 * 8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) = N3.frac (-24661355479740104599723895008926364080742530148956334837785220811335100457522235293891274789433829122555008711567566966545134287361681518712744340654001897002497) (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-24661355479740104599723895008926364080742530148956334837785220811335100457522235293891274789433829122555008711567566966545134287361681518712744340654001897002497 : Int) * 100000000000000000000 + (-346573590279972654709 : Int) * 281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840) * (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 : Int) = (-19061685209130324383297570307038630233298360629501960894673066936864700629613111838005488719538689075044067426307654360087219705611750652420204698198624940558879733617116024637 : Int) * 281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 * 100000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogK : Rat) * L2.hi)) = N3.frac (-19061685209130324383297570307038630233298360629501960894673066936864700629613111838005488719538689075044067426307654360087219705611750652420204698198624940558879733617116024637) (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-40826342354996678850515525385965313425404333164071535001347677436846597311180446166641271683431733242406938029494072608882423379213775384 : Int) * 8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 + (35318184128006875540730393160890359768942101501375959618106360757830790561680899050550903932517568118693976546435056749534230782693568898982283 : Int) * 465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055) * (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) = (-24661355479740102127451006048445076229615008886631151011838115715017927190076982245735935471770895583991733435337798657966776036907709051316589552104178968242687 : Int) * 465594572138682279726549505646748944629572896808720573127627782129340195959782792102398607455265998703146476489014367622299714062084477055 * 8035563448652552596789913122119376854596762579848238657092497472600367820810403550564664680829918998265179677000806421542959350575829022491045824663960497946624 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) = N3.frac (-24661355479740102127451006048445076229615008886631151011838115715017927190076982245735935471770895583991733435337798657966776036907709051316589552104178968242687) (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1007205476453 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-24661355479740102127451006048445076229615008886631151011838115715017927190076982245735935471770895583991733435337798657966776036907709051316589552104178968242687 : Int) * 1007205476453 + (1 : Int) * 281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840) * (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) = (-24661355479460869411507802696991717132641824321675475490501129515160746644917088688156694964656766952996932434972073446670015072875211217117530355473070910417407 : Int) * 281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 * 1007205476453 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogUp - q11EdgeS005G038082E0LogDown) / q11EdgeS005G038082E0LogDown)) = N3.frac (-24661355479460869411507802696991717132641824321675475490501129515160746644917088688156694964656766952996932434972073446670015072875211217117530355473070910417407) (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-24661355479460869411507802696991717132641824321675475490501129515160746644917088688156694964656766952996932434972073446670015072875211217117530355473070910417407 : Int) * 200000000000000000000 + (-693147180559945309417 : Int) * 281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840) * (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 : Int) = (-19061685209124998394725977672542917120418818457572568074375090924679645934911033330325746970854399471030492967312965766326318718788447211842407154262244533883140006228425208003 : Int) * 281244720702839340887646959274178189910886690294688352998237411541012873728364124269763263829047164939281288695028224754003577270154015787186603863238617428131840 * 200000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogUp - q11EdgeS005G038082E0LogDown) / q11EdgeS005G038082E0LogDown)) + ((q11EdgeS005G038082E0LogK : Rat) * L2.lo)) = N3.frac (-19061685209124998394725977672542917120418818457572568074375090924679645934911033330325746970854399471030492967312965766326318718788447211842407154262244533883140006228425208003) (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-3907029212270 : Int) * 5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 ≤ (-19061685209130324383297570307038630233298360629501960894673066936864700629613111838005488719538689075044067426307654360087219705611750652420204698198624940558879733617116024637 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-19061685209130324383297570307038630233298360629501960894673066936864700629613111838005488719538689075044067426307654360087219705611750652420204698198624940558879733617116024637 : Int) * 1099511627776 < ((-3907029212270 : Int)+1) * 5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogK : Rat) * L2.hi))) = N3.frac (-3907029212270) 1099511627776 := root129_rdn_cert (-3907029212270 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-3907029212268 : Int)-1) * 5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 < (-19061685209124998394725977672542917120418818457572568074375090924679645934911033330325746970854399471030492967312965766326318718788447211842407154262244533883140006228425208003 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-19061685209124998394725977672542917120418818457572568074375090924679645934911033330325746970854399471030492967312965766326318718788447211842407154262244533883140006228425208003 : Int) * 1099511627776 ≤ (-3907029212268 : Int) * 5364317335182940309288920579417766378610357099431769428219555121250398134772570119281068111973708437715173505688251967506476922419624629729969098343632076800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogUp - q11EdgeS005G038082E0LogDown) / q11EdgeS005G038082E0LogDown)) + ((q11EdgeS005G038082E0LogK : Rat) * L2.lo))) = N3.frac (-3907029212268) 1099511627776 := root129_rup_cert (-3907029212268 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082E0LogPositive.lo = N3.frac (-1953514606135) (549755813888) := by simp only [q11EdgeS005G038082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082E0LogPositive.hi = N3.frac (-976757303067) (274877906944) := by simp only [q11EdgeS005G038082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-3907029212270 : Int) * 549755813888 = (-1953514606135 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogK : Rat) * L2.hi))) = q11EdgeS005G038082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-3907029212268 : Int) * 274877906944 = (-976757303067 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082E0LogY * q11EdgeS005G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082E0LogY) * q11EdgeS005G038082E0LogP6) / ((1 : Rat) - (q11EdgeS005G038082E0LogY ^ 2))))) + ((q11EdgeS005G038082E0LogUp - q11EdgeS005G038082E0LogDown) / q11EdgeS005G038082E0LogDown)) + ((q11EdgeS005G038082E0LogK : Rat) * L2.lo))) = q11EdgeS005G038082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082E0LogValue : QI := ⟨((-1953514606135 : Rat) / 549755813888), ((-976757303067 : Rat) / 274877906944)⟩
theorem q11EdgeS005G038082E0LogValue_exact : logI q11EdgeS005G038082E0LogArgument = q11EdgeS005G038082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082E0LogArgument q11EdgeS005G038082E0LogK q11EdgeS005G038082E0LogPositive q11EdgeS005G038082E0LogValue q11EdgeS005G038082E0LogK_exact q11EdgeS005G038082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E0LogArgument = N3.frac (24370031626631926047009759389907052422379994321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (24370031626631926047009759389907052422379994321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082E0LogPositive.lo = N3.frac (-1953514606135) (549755813888) := by simp only [q11EdgeS005G038082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082E0LogPositive.hi = N3.frac (-976757303067) (274877906944) := by simp only [q11EdgeS005G038082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082E0LogValue.lo = N3.frac (-1953514606135) (549755813888) := by simp only [q11EdgeS005G038082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082E0LogValue.hi = N3.frac (-976757303067) (274877906944) := by simp only [q11EdgeS005G038082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1953514606135 : Int) * 549755813888 = (-1953514606135 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082E0LogPositive.lo = q11EdgeS005G038082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-976757303067 : Int) * 274877906944 = (-976757303067 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082E0LogPositive.hi = q11EdgeS005G038082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082E0AtanMagnitude : Rat := ((135388489290472022387639 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082E0AtanReduced : Rat := ((77717363531425000000000 : Rat) / 135388489290472022387639)
def q11EdgeS005G038082E0AtanRatio : Rat := ((20046237772377977612361 : Rat) / 348494342112369044775278)
def q11EdgeS005G038082E0AtanDown : Rat := ((63246569199 : Rat) / 1099511627776)
def q11EdgeS005G038082E0AtanUp : Rat := ((3952910575 : Rat) / 68719476736)
def q11EdgeS005G038082E0AtanIndex : Nat := 2
theorem q11EdgeS005G038082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082E0AtanArgument = q11EdgeS005G038082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082E0AtanArgument = N3.frac (-135388489290472022387639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-135388489290472022387639 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082E0AtanArgument) = N3.frac (135388489290472022387639) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-135388489290472022387639) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082E0AtanMagnitude = N3.frac (135388489290472022387639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135388489290472022387639 : Int) * 77717363531425000000000 = (135388489290472022387639 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082E0AtanArgument) = q11EdgeS005G038082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082E0AtanMagnitude = q11EdgeS005G038082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G038082E0AtanMagnitude = N3.frac (135388489290472022387639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (135388489290472022387639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (135388489290472022387639 : Int) = (77717363531425000000000 : Int) * 1 * (135388489290472022387639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082E0AtanMagnitude) = N3.frac (77717363531425000000000) (135388489290472022387639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082E0AtanReduced = N3.frac (77717363531425000000000) (135388489290472022387639) := by simp only [q11EdgeS005G038082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 135388489290472022387639 = (77717363531425000000000 : Int) * 135388489290472022387639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082E0AtanMagnitude) = q11EdgeS005G038082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082E0AtanIndex_exact : atIdx q11EdgeS005G038082E0AtanReduced = q11EdgeS005G038082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G038082E0AtanReduced = N3.frac (77717363531425000000000) (135388489290472022387639) := by simp only [q11EdgeS005G038082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (135388489290472022387639 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 135388489290472022387639 ≤ (77717363531425000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G038082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (135388489290472022387639 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 135388489290472022387639 ≤ (77717363531425000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G038082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (135388489290472022387639 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (77717363531425000000000 : Int) * 8 < (5 : Int) * 135388489290472022387639 := by decide +kernel
  have hBridge37 : q11EdgeS005G038082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G038082E0AtanIndex]
theorem q11EdgeS005G038082E0AtanRatio_exact : (q11EdgeS005G038082E0AtanReduced - (q11EdgeS005G038082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082E0AtanReduced * ((q11EdgeS005G038082E0AtanIndex : Rat) / 4)) = q11EdgeS005G038082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G038082E0AtanReduced = N3.frac (77717363531425000000000) (135388489290472022387639) := by simp only [q11EdgeS005G038082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G038082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G038082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G038082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (270776978580944044775278 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 2 - (1 : Int) * 135388489290472022387639) * (270776978580944044775278 : Int) = (20046237772377977612361 : Int) * 135388489290472022387639 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082E0AtanReduced - ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (20046237772377977612361) (270776978580944044775278) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (1 : Int) * (135388489290472022387639 : Int) = (38858681765712500000000 : Int) * 135388489290472022387639 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082E0AtanReduced * ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (38858681765712500000000) (135388489290472022387639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 135388489290472022387639 + (38858681765712500000000 : Int) * 1) * (135388489290472022387639 : Int) = (174247171056184522387639 : Int) * 1 * 135388489290472022387639 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082E0AtanReduced * ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (174247171056184522387639) (135388489290472022387639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (270776978580944044775278 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (135388489290472022387639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (348494342112369044775278 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174247171056184522387639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (20046237772377977612361 : Int) * 135388489290472022387639 * (348494342112369044775278 : Int) = (20046237772377977612361 : Int) * 270776978580944044775278 * (174247171056184522387639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082E0AtanReduced - ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082E0AtanReduced * ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20046237772377977612361) (348494342112369044775278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082E0AtanRatio = N3.frac (20046237772377977612361) (348494342112369044775278) := by simp only [q11EdgeS005G038082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (348494342112369044775278 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (348494342112369044775278 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (20046237772377977612361 : Int) * 348494342112369044775278 = (20046237772377977612361 : Int) * 348494342112369044775278 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082E0AtanReduced - ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082E0AtanReduced * ((q11EdgeS005G038082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082E0AtanDown_exact : rdn q11EdgeS005G038082E0AtanRatio = q11EdgeS005G038082E0AtanDown := by
  have hBridge1 : q11EdgeS005G038082E0AtanRatio = N3.frac (20046237772377977612361) (348494342112369044775278) := by simp only [q11EdgeS005G038082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (348494342112369044775278 : Nat) := by decide +kernel
  have hInt3 : (63246569199 : Int) * 348494342112369044775278 ≤ (20046237772377977612361 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20046237772377977612361 : Int) * 1099511627776 < ((63246569199 : Int)+1) * 348494342112369044775278 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082E0AtanRatio) = N3.frac (63246569199) 1099511627776 := root129_rdn_cert (63246569199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63246569199 : Int) * 1099511627776 = (63246569199 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082E0AtanRatio) = q11EdgeS005G038082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082E0AtanUp_exact : rup q11EdgeS005G038082E0AtanRatio = q11EdgeS005G038082E0AtanUp := by
  have hBridge1 : q11EdgeS005G038082E0AtanRatio = N3.frac (20046237772377977612361) (348494342112369044775278) := by simp only [q11EdgeS005G038082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (348494342112369044775278 : Nat) := by decide +kernel
  have hInt3 : ((63246569200 : Int)-1) * 348494342112369044775278 < (20046237772377977612361 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20046237772377977612361 : Int) * 1099511627776 ≤ (63246569200 : Int) * 348494342112369044775278 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082E0AtanRatio) = N3.frac (63246569200) 1099511627776 := root129_rup_cert (63246569200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082E0AtanUp = N3.frac (3952910575) (68719476736) := by simp only [q11EdgeS005G038082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63246569200 : Int) * 68719476736 = (3952910575 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082E0AtanRatio) = q11EdgeS005G038082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082E0AtanH0 : Rat := ((90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447 : Rat) / (35 * 2 ^ 400))
def q11EdgeS005G038082E0AtanH1 : Rat := ((74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739 : Rat) / (105 * 2 ^ 320))
def q11EdgeS005G038082E0AtanH2 : Rat := ((12338773504803095320533937528069465929847934881589314015984953176684523607 : Rat) / (35 * 2 ^ 240))
def q11EdgeS005G038082E0AtanH3 : Rat := ((1457750596413502574085389551405399666306444918965 : Rat) / (7 * 2 ^ 160))
def q11EdgeS005G038082E0AtanH4 : Rat := ((1205652987192902351113957 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G038082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082E0AtanP1 : Rat := ((4000128515443895501601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082E0AtanP2 : Rat := ((16001028140067383332465819721371603393563201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082E0AtanP3 : Rat := ((64006168939503738501999177940612367639268813722879885922590184801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082E0AtanP4 : Rat := ((256032901539228264797909654413162169788740196645452589891294080053481529254399181366401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082E0AtanP5 : Rat := ((1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082E0AtanP6 : Rat := ((4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082E0AtanH6_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 6 0 = q11EdgeS005G038082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082E0AtanH5_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 5 1 = q11EdgeS005G038082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4000128515443895501601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH6)) = q11EdgeS005G038082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E0AtanDown ^ 2) 5 0 q11EdgeS005G038082E0AtanH6 q11EdgeS005G038082E0AtanH5 q11EdgeS005G038082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9cdd6d1610100da : q11EdgeS005G038082E0AtanH4 = N3.frac (1205652987192902351113957) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanH4_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 4 2 = q11EdgeS005G038082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH4 = N3.frac (1205652987192902351113957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9cdd6d1610100da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4000128515443895501601 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-363648046858535954691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH5) = N3.frac (-363648046858535954691) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-363648046858535954691 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205652987192902351113957 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH5)) = N3.frac (1205652987192902351113957) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205652987192902351113957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205652987192902351113957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH5)) = q11EdgeS005G038082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E0AtanDown ^ 2) 4 1 q11EdgeS005G038082E0AtanH5 q11EdgeS005G038082E0AtanH4 q11EdgeS005G038082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b66bfadc855eaec : q11EdgeS005G038082E0AtanH3 = N3.frac (1457750596413502574085389551405399666306444918965) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanH3_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 3 3 = q11EdgeS005G038082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH3 = N3.frac (1457750596413502574085389551405399666306444918965) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b66bfadc855eaec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E0AtanH4 = N3.frac (1205652987192902351113957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9cdd6d1610100da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4000128515443895501601 : Int) * (1205652987192902351113957 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-535862988200049159756468758697621907069660573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH4) = N3.frac (-535862988200049159756468758697621907069660573) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-535862988200049159756468758697621907069660573 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1457750596413502574085389551405399666306444918965 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH4)) = N3.frac (1457750596413502574085389551405399666306444918965) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1457750596413502574085389551405399666306444918965 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1457750596413502574085389551405399666306444918965 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH4)) = q11EdgeS005G038082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E0AtanDown ^ 2) 3 2 q11EdgeS005G038082E0AtanH4 q11EdgeS005G038082E0AtanH3 q11EdgeS005G038082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c10992ddbf8ac1c4 : q11EdgeS005G038082E0AtanH2 = N3.frac (12338773504803095320533937528069465929847934881589314015984953176684523607) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanH2_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 2 4 = q11EdgeS005G038082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH2 = N3.frac (12338773504803095320533937528069465929847934881589314015984953176684523607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c10992ddbf8ac1c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E0AtanH3 = N3.frac (1457750596413502574085389551405399666306444918965) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b66bfadc855eaec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-4000128515443895501601 : Int) * (1457750596413502574085389551405399666306444918965 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-5831189729118997309828995426192736188890479308003738173258046472762965 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH3) = N3.frac (-5831189729118997309828995426192736188890479308003738173258046472762965) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-5831189729118997309828995426192736188890479308003738173258046472762965 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12338773504803095320533937528069465929847934881589314015984953176684523607 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH3)) = N3.frac (12338773504803095320533937528069465929847934881589314015984953176684523607) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12338773504803095320533937528069465929847934881589314015984953176684523607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12338773504803095320533937528069465929847934881589314015984953176684523607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH3)) = q11EdgeS005G038082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E0AtanDown ^ 2) 2 3 q11EdgeS005G038082E0AtanH3 q11EdgeS005G038082E0AtanH2 q11EdgeS005G038082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3b719e3cdaf45ab : q11EdgeS005G038082E0AtanH1 = N3.frac (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanH1_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 1 5 = q11EdgeS005G038082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH1 = N3.frac (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3b719e3cdaf45ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E0AtanH2 = N3.frac (12338773504803095320533937528069465929847934881589314015984953176684523607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c10992ddbf8ac1c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4000128515443895501601 : Int) * (12338773504803095320533937528069465929847934881589314015984953176684523607 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-49356679742166477105986567311305111640971707529810592446547650098202736561984228589662990794807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH2) = N3.frac (-49356679742166477105986567311305111640971707529810592446547650098202736561984228589662990794807) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-49356679742166477105986567311305111640971707529810592446547650098202736561984228589662990794807 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH2)) = N3.frac (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH2)) = q11EdgeS005G038082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E0AtanDown ^ 2) 1 4 q11EdgeS005G038082E0AtanH2 q11EdgeS005G038082E0AtanH1 q11EdgeS005G038082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_56978c2fb3c31952 : q11EdgeS005G038082E0AtanH0 = N3.frac (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanH0_exact : hsum (-q11EdgeS005G038082E0AtanDown ^ 2) 0 6 = q11EdgeS005G038082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge8 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (-4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E0AtanH0 = N3.frac (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56978c2fb3c31952
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E0AtanH1 = N3.frac (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3b719e3cdaf45ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4000128515443895501601 : Int) * (74611476218005353452507800014000408676171743159893415170806813323483082192636466565034684070395739 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-99485164533002423143004239298141560328595899027691367563953785934829609896983248525992405649512199827262821985992692713 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH1) = N3.frac (-99485164533002423143004239298141560328595899027691367563953785934829609896983248525992405649512199827262821985992692713) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-99485164533002423143004239298141560328595899027691367563953785934829609896983248525992405649512199827262821985992692713 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH1)) = N3.frac (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082E0AtanDown ^ 2)) * q11EdgeS005G038082E0AtanH1)) = q11EdgeS005G038082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E0AtanDown ^ 2) 0 5 q11EdgeS005G038082E0AtanH1 q11EdgeS005G038082E0AtanH0 q11EdgeS005G038082E0AtanH1_exact hBridge33
theorem q11EdgeS005G038082E0AtanP0_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa5257f962615731 : q11EdgeS005G038082E0AtanP1 = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanP1_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP1 = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa5257f962615731
  have hBridge2 : q11EdgeS005G038082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge10 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4000128515443895501601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E0AtanP0 * (q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4000128515443895501601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4000128515443895501601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E0AtanP0 * (q11EdgeS005G038082E0AtanDown ^ 2)) = q11EdgeS005G038082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0AtanDown ^ 2) 0 q11EdgeS005G038082E0AtanP0 q11EdgeS005G038082E0AtanP1 q11EdgeS005G038082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82a8ca3a8996f6ee : q11EdgeS005G038082E0AtanP2 = N3.frac (16001028140067383332465819721371603393563201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanP2_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP2 = N3.frac (16001028140067383332465819721371603393563201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82a8ca3a8996f6ee
  have hBridge2 : q11EdgeS005G038082E0AtanP1 = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa5257f962615731
  have hBridge3 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge10 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4000128515443895501601 : Int) * (4000128515443895501601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16001028140067383332465819721371603393563201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E0AtanP1 * (q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (16001028140067383332465819721371603393563201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16001028140067383332465819721371603393563201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16001028140067383332465819721371603393563201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E0AtanP1 * (q11EdgeS005G038082E0AtanDown ^ 2)) = q11EdgeS005G038082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0AtanDown ^ 2) 1 q11EdgeS005G038082E0AtanP1 q11EdgeS005G038082E0AtanP2 q11EdgeS005G038082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_44ecfd6fdcd71270 : q11EdgeS005G038082E0AtanP3 = N3.frac (64006168939503738501999177940612367639268813722879885922590184801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanP3_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP3 = N3.frac (64006168939503738501999177940612367639268813722879885922590184801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44ecfd6fdcd71270
  have hBridge2 : q11EdgeS005G038082E0AtanP2 = N3.frac (16001028140067383332465819721371603393563201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82a8ca3a8996f6ee
  have hBridge3 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge10 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16001028140067383332465819721371603393563201 : Int) * (4000128515443895501601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (64006168939503738501999177940612367639268813722879885922590184801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E0AtanP2 * (q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (64006168939503738501999177940612367639268813722879885922590184801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64006168939503738501999177940612367639268813722879885922590184801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (64006168939503738501999177940612367639268813722879885922590184801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E0AtanP2 * (q11EdgeS005G038082E0AtanDown ^ 2)) = q11EdgeS005G038082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0AtanDown ^ 2) 2 q11EdgeS005G038082E0AtanP2 q11EdgeS005G038082E0AtanP3 q11EdgeS005G038082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0d64b0188580df1 : q11EdgeS005G038082E0AtanP4 = N3.frac (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanP4_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP4 = N3.frac (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0d64b0188580df1
  have hBridge2 : q11EdgeS005G038082E0AtanP3 = N3.frac (64006168939503738501999177940612367639268813722879885922590184801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44ecfd6fdcd71270
  have hBridge3 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge10 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64006168939503738501999177940612367639268813722879885922590184801 : Int) * (4000128515443895501601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E0AtanP3 * (q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E0AtanP3 * (q11EdgeS005G038082E0AtanDown ^ 2)) = q11EdgeS005G038082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0AtanDown ^ 2) 3 q11EdgeS005G038082E0AtanP3 q11EdgeS005G038082E0AtanP4 q11EdgeS005G038082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87dd9752c4fa2bda : q11EdgeS005G038082E0AtanP5 = N3.frac (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanP5_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP5 = N3.frac (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87dd9752c4fa2bda
  have hBridge2 : q11EdgeS005G038082E0AtanP4 = N3.frac (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0d64b0188580df1
  have hBridge3 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge10 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256032901539228264797909654413162169788740196645452589891294080053481529254399181366401 : Int) * (4000128515443895501601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E0AtanP4 * (q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E0AtanP4 * (q11EdgeS005G038082E0AtanDown ^ 2)) = q11EdgeS005G038082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0AtanDown ^ 2) 4 q11EdgeS005G038082E0AtanP4 q11EdgeS005G038082E0AtanP5 q11EdgeS005G038082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bbc75623f06fde26 : q11EdgeS005G038082E0AtanP6 = N3.frac (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanP6_exact : (q11EdgeS005G038082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G038082E0AtanP6 = N3.frac (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbc75623f06fde26
  have hBridge2 : q11EdgeS005G038082E0AtanP5 = N3.frac (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87dd9752c4fa2bda
  have hBridge3 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63246569199 : Int) * (63246569199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4000128515443895501601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E0AtanDown ^ 2) = (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanDown) := pow_two q11EdgeS005G038082E0AtanDown
  have hBridge10 : (q11EdgeS005G038082E0AtanDown ^ 2) = N3.frac (4000128515443895501601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1024164510338906226367204296592790543633222371183112607696570754818084717924670886911167383173037344463108001 : Int) * (4000128515443895501601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E0AtanP5 * (q11EdgeS005G038082E0AtanDown ^ 2)) = N3.frac (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E0AtanP5 * (q11EdgeS005G038082E0AtanDown ^ 2)) = q11EdgeS005G038082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E0AtanDown ^ 2) 5 q11EdgeS005G038082E0AtanP5 q11EdgeS005G038082E0AtanP6 q11EdgeS005G038082E0AtanP5_exact hBridge19
def q11EdgeS005G038082E0AtanSeries : QI := ⟨((89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499 : Rat) / (455 * 2 ^ 520)), ((89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS005G038082E0AtanShifted : QI := ⟨((77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987 : Rat) / (43392181396484375 * 2 ^ 520)), ((15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS005G038082E0AtanPositive : QI := ⟨((31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999 : Rat) / (8678436279296875 * 2 ^ 520)), ((156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G038082E0AtanValue : QI := ⟨((-577072969443 : Rat) / 549755813888), ((-288536484721 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6750fb7d2cd8166f : q11EdgeS005G038082E0AtanSeries.lo = N3.frac (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc9c271f190a6601 : q11EdgeS005G038082E0AtanSeries.hi = N3.frac (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanSeries_exact : atser q11EdgeS005G038082E0AtanRatio = q11EdgeS005G038082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082E0AtanRatio q11EdgeS005G038082E0AtanDown q11EdgeS005G038082E0AtanUp q11EdgeS005G038082E0AtanH0 q11EdgeS005G038082E0AtanP6 q11EdgeS005G038082E0AtanSeries
    q11EdgeS005G038082E0AtanDown_exact q11EdgeS005G038082E0AtanUp_exact q11EdgeS005G038082E0AtanH0_exact q11EdgeS005G038082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E0AtanDown = N3.frac (63246569199) (1099511627776) := by simp only [q11EdgeS005G038082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082E0AtanUp = N3.frac (3952910575) (68719476736) := by simp only [q11EdgeS005G038082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082E0AtanH0 = N3.frac (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56978c2fb3c31952
  have hBridge7 : q11EdgeS005G038082E0AtanP6 = N3.frac (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbc75623f06fde26
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63246569199 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (63246569199 : Int) * (90279260568508798214814166780807274041211106849995131581509123692987837160692458563511594959155311900429348197060169575447 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (5709853500780743786533571866227854322730014647155600002383027100498405674049079263294576227023076012698932968555831903420183136856953 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanH0) = N3.frac (5709853500780743786533571866227854322730014647155600002383027100498405674049079263294576227023076012698932968555831903420183136856953) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63246569199 : Int) * (4096789662312293129041330097490311000261703641911881749927363522876830726273768540092985300446672051828821659323904861143331409601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) = N3.frac (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) / (13 : Rat)) = N3.frac (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((5709853500780743786533571866227854322730014647155600002383027100498405674049079263294576227023076012698932968555831903420183136856953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanH0) - ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) / (13 : Rat))) = N3.frac (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((5709853500780743786533571866227854322730014647155600002383027100498405674049079263294576227023076012698932968555831903420183136856953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (259107890871182289734284720541922370910082746497810145757086210273257894083083329389500200699190249535250883579059352355194196254719859479599 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (89736261203040673832526053890324768267222322695716113209386469413869899091902978068722743881945190477784104238487601335023152773092900444942459845394011128429 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanH0) + ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) / (13 : Rat))) = N3.frac (89736261203040673832526053890324768267222322695716113209386469413869899091902978068722743881945190477784104238487601335023152773092900444942459845394011128429) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3952910575 : Int) * 1099511627776 - (63246569199 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082E0AtanUp - q11EdgeS005G038082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((89736261203040673832526053890324768267222322695716113209386469413869899091902978068722743881945190477784104238487601335023152773092900444942459845394011128429 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanH0) + ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G038082E0AtanUp - q11EdgeS005G038082E0AtanDown)) = N3.frac (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082E0AtanSeries.lo = N3.frac (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6750fb7d2cd8166f
  have hBridge52 : q11EdgeS005G038082E0AtanSeries.hi = N3.frac (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc9c271f190a6601
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanH0) - ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) / (13 : Rat))) = q11EdgeS005G038082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanH0) + ((q11EdgeS005G038082E0AtanDown * q11EdgeS005G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G038082E0AtanUp - q11EdgeS005G038082E0AtanDown)) = q11EdgeS005G038082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2ef9edac67f9d207 : q11EdgeS005G038082E0AtanShifted.lo = N3.frac (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68255105a572e5cc : q11EdgeS005G038082E0AtanShifted.hi = N3.frac (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanShifted_exact : atanS q11EdgeS005G038082E0AtanReduced = q11EdgeS005G038082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082E0AtanReduced q11EdgeS005G038082E0AtanRatio q11EdgeS005G038082E0AtanIndex q11EdgeS005G038082E0AtanSeries q11EdgeS005G038082E0AtanShifted
    q11EdgeS005G038082E0AtanIndex_exact q11EdgeS005G038082E0AtanRatio_exact q11EdgeS005G038082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082E0AtanSeries.lo = N3.frac (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6750fb7d2cd8166f
  have hBridge9 : q11EdgeS005G038082E0AtanSeries.hi = N3.frac (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc9c271f190a6601
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (89736261203040655694973692907564486867291884761150149503594214567159696095868258940670158066112133212770055295170133867461302238938235581348722015003847556499 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G038082E0AtanSeries.lo) = N3.frac (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (89736261204461069422919830355603395006778213364831725364299031287510815508532522209885737239099929754677993085365322588683392786510329273876536015208373158509 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G038082E0AtanSeries.hi) = N3.frac (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G038082E0AtanShifted.lo = N3.frac (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ef9edac67f9d207
  have hBridge21 : q11EdgeS005G038082E0AtanShifted.hi = N3.frac (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68255105a572e5cc
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G038082E0AtanSeries.lo) = q11EdgeS005G038082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G038082E0AtanSeries.hi) = q11EdgeS005G038082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G038082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bca0a9b7d8dbfa52 : q11EdgeS005G038082E0AtanPositive.lo = N3.frac (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0322f9f6bcf215fa : q11EdgeS005G038082E0AtanPositive.hi = N3.frac (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E0AtanPositive_exact : atanP q11EdgeS005G038082E0AtanMagnitude = q11EdgeS005G038082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082E0AtanMagnitude q11EdgeS005G038082E0AtanReduced q11EdgeS005G038082E0AtanShifted q11EdgeS005G038082E0AtanPositive
    q11EdgeS005G038082E0AtanReduced_exact q11EdgeS005G038082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E0AtanMagnitude = N3.frac (135388489290472022387639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (135388489290472022387639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082E0AtanShifted.lo = N3.frac (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ef9edac67f9d207
  have hBridge24 : q11EdgeS005G038082E0AtanShifted.hi = N3.frac (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68255105a572e5cc
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) - (15522650882178689080488345562199220219835444991493230666529072920623724327028723308086593321292705300742836214130328880969702051229808641106036021583418611970787059793285369 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999 : Int) * 100000000000000000000 * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082E0AtanShifted.hi) = N3.frac (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (77613254410757984193191479959078965684133898480847139277618965634313907299387171255953797690980932653219241256232310981951226181517003602513206683723285349351562500863453987 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082E0AtanShifted.lo) = N3.frac (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082E0AtanPositive.lo = N3.frac (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bca0a9b7d8dbfa52
  have hBridge46 : q11EdgeS005G038082E0AtanPositive.hi = N3.frac (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0322f9f6bcf215fa
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082E0AtanShifted.hi) = q11EdgeS005G038082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082E0AtanShifted.lo) = q11EdgeS005G038082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082E0AtanValue_exact : atanI q11EdgeS005G038082E0AtanArgument = q11EdgeS005G038082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082E0AtanArgument q11EdgeS005G038082E0AtanMagnitude q11EdgeS005G038082E0AtanPositive q11EdgeS005G038082E0AtanValue
    q11EdgeS005G038082E0AtanMagnitude_exact q11EdgeS005G038082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E0AtanArgument = N3.frac (-135388489290472022387639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-135388489290472022387639 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082E0AtanPositive.lo = N3.frac (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bca0a9b7d8dbfa52
  have hBridge10 : q11EdgeS005G038082E0AtanPositive.hi = N3.frac (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0322f9f6bcf215fa
  have hBridge11 : (-q11EdgeS005G038082E0AtanPositive.hi) = N3.frac (-156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : (-1154145938886 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (-156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15100320413969898677299211520455148736875929163402068157714842604858400671125911587816236990997973069948489522426530426327118482979279098640538780817518337323231421799596032 rfl
  have hInt14 : (-156340007997933903989098354059423451610783322517927872437467717670278234931984940687950759088104033348286165578639035187641299685179916267248499050005700993158826504134300893 : Int) * 1099511627776 < ((-1154145938886 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133838952245304556408300919685200612688981283931557379763774914643515687065286780659372552209830666080416854605377452804592266689858506285285909224499089662676768578200403967 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082E0AtanPositive.hi)) = N3.frac (-1154145938886) 1099511627776 := root129_rdn_cert (-1154145938886 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082E0AtanPositive.lo) = N3.frac (-31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((-1154145938884 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (-31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3020444651348623678283556889524529516607672603405172121850643390214716434247612329753114668122719478768785890116551175772853675730937665816021918580829210564836641552203775 rfl
  have hInt19 : (-31268001599559688555820681968841988784062399077056115915062406527199744671324209323445943946787875207311056363643111713798437777981771349615385739989540871147364293200948999 : Int) * 1099511627776 ≤ (-1154145938884 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26767409880506267338836469351606622768563770015586717462447308059460101113034926119684643172043008351304282935444245470411023358836619410969267682482492389435163358447796224 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082E0AtanPositive.lo)) = N3.frac (-1154145938884) 1099511627776 := root129_rup_cert (-1154145938884 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082E0AtanValue.lo = N3.frac (-577072969443) (549755813888) := by simp only [q11EdgeS005G038082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082E0AtanValue.hi = N3.frac (-288536484721) (274877906944) := by simp only [q11EdgeS005G038082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1154145938886 : Int) * 549755813888 = (-577072969443 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082E0AtanPositive.hi)) = q11EdgeS005G038082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1154145938884 : Int) * 274877906944 = (-288536484721 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082E0AtanPositive.lo)) = q11EdgeS005G038082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082E0 : EV := ⟨⟨((350774693037 : Rat) / 1099511627776), ((175387346519 : Rat) / 549755813888)⟩, ⟨((-1953514606135 : Rat) / 1099511627776), ((-976757303067 : Rat) / 549755813888)⟩, ⟨((-577072969443 : Rat) / 549755813888), ((-288536484721 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G038082E0AtU_exact : edge q11EdgeS005G038082E0U q11EdgeS005G038082Y = q11EdgeS005G038082E0 := by
  refine q11Edge082_exact q11EdgeS005G038082E0U q11EdgeS005G038082Y q11EdgeS005G038082E0LogArgument q11EdgeS005G038082E0AtanArgument q11EdgeS005G038082E0LogValue q11EdgeS005G038082E0AtanValue q11EdgeS005G038082E0
    q11EdgeS005G038082E0LogArgument_exact q11EdgeS005G038082E0AtanArgument_exact q11EdgeS005G038082E0LogValue_exact q11EdgeS005G038082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E0U = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-135388489290472022387639 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082E0LogValue.lo = N3.frac (-1953514606135) (549755813888) := by simp only [q11EdgeS005G038082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082E0LogValue.hi = N3.frac (-976757303067) (274877906944) := by simp only [q11EdgeS005G038082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1953514606135 : Int) * (1099511627776 : Int) = (-1953514606135 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) = N3.frac (-1953514606135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-976757303067 : Int) * (549755813888 : Int) = (-976757303067 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) = N3.frac (-976757303067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082E0AtanValue.lo = N3.frac (-577072969443) (549755813888) := by simp only [q11EdgeS005G038082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082E0AtanValue.hi = N3.frac (-288536484721) (274877906944) := by simp only [q11EdgeS005G038082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-976757303067 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1526513116955 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1526513116955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (101448057607433813996551045906432000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-135388489290472022387639 : Int) * (-1526513116955 : Int) * (101448057607433813996551045906432000 : Int) = (41334460957325416655635470230663849 : Int) * 922664708991158604445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) - (1 : Rat))) = N3.frac (41334460957325416655635470230663849) (101448057607433813996551045906432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-577072969443 : Int) * (1585125900116153343696110092288 : Int) = (-140151842969876692485144609375 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.lo) = N3.frac (-140151842969876692485144609375) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (101448057607433813996551045906432000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (101448057607433813996551045906432000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((41334460957325416655635470230663849 : Int) * 1585125900116153343696110092288 + (-140151842969876692485144609375 : Int) * 101448057607433813996551045906432000) * (101448057607433813996551045906432000 : Int) = (32364743007253308336586215230663849 : Int) * 101448057607433813996551045906432000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.lo)) = N3.frac (32364743007253308336586215230663849) (101448057607433813996551045906432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1953514606135 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-3053026233911 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) - (1 : Rat)) = N3.frac (-3053026233911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-135388489290472022387639 : Int) * (-3053026233911 : Int) * (1014480576074338139965510459064320000 : Int) = (413344609573389555045645174329026129 : Int) * 922664708991158604445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) - (1 : Rat))) = N3.frac (413344609573389555045645174329026129) (1014480576074338139965510459064320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-288536484721 : Int) * (792562950058076671848055046144 : Int) = (-70075921484816912862054453125 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.hi) = N3.frac (-70075921484816912862054453125) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((413344609573389555045645174329026129 : Int) * 792562950058076671848055046144 + (-70075921484816912862054453125 : Int) * 1014480576074338139965510459064320000) * (1014480576074338139965510459064320000 : Int) = (323647430072823906582215474329026129 : Int) * 1014480576074338139965510459064320000 * 792562950058076671848055046144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.hi)) = N3.frac (323647430072823906582215474329026129) (1014480576074338139965510459064320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (101448057607433813996551045906432000 : Nat) := by decide +kernel
  have hInt79 : (350774693037 : Int) * 101448057607433813996551045906432000 ≤ (32364743007253308336586215230663849 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (32364743007253308336586215230663849 : Int) * 1099511627776 < ((350774693037 : Int)+1) * 101448057607433813996551045906432000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.lo))) = N3.frac (350774693037) 1099511627776 := root129_rdn_cert (350774693037 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1014480576074338139965510459064320000 : Nat) := by decide +kernel
  have hInt83 : ((350774693038 : Int)-1) * 1014480576074338139965510459064320000 < (323647430072823906582215474329026129 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (323647430072823906582215474329026129 : Int) * 1099511627776 ≤ (350774693038 : Int) * 1014480576074338139965510459064320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.hi))) = N3.frac (350774693038) 1099511627776 := root129_rup_cert (350774693038 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082E0.g.lo = N3.frac (350774693037) (1099511627776) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (350774693037 : Int) * 1099511627776 = (350774693037 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.lo))) = q11EdgeS005G038082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082E0.g.hi = N3.frac (175387346519) (549755813888) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (350774693038 : Int) * 549755813888 = (175387346519 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E0AtanValue.hi))) = q11EdgeS005G038082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082E0.l.lo = N3.frac (-1953514606135) (1099511627776) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1953514606135 : Int) * 1099511627776 = (-1953514606135 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.lo) = q11EdgeS005G038082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082E0.l.hi = N3.frac (-976757303067) (549755813888) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-976757303067 : Int) * 549755813888 = (-976757303067 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E0LogValue.hi) = q11EdgeS005G038082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082E0.a.lo = N3.frac (-577072969443) (549755813888) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-577072969443 : Int) * 549755813888 = (-577072969443 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082E0AtanValue.lo = q11EdgeS005G038082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082E0.a.hi = N3.frac (-288536484721) (274877906944) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-288536484721 : Int) * 274877906944 = (-288536484721 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082E0AtanValue.hi = q11EdgeS005G038082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082E0_exact : edge (q11EdgeS005G038082X) q11EdgeS005G038082Y = q11EdgeS005G038082E0 := by
  rw [q11EdgeS005G038082E0U_exact]
  exact q11EdgeS005G038082E0AtU_exact

end Li2Lean.P0.Q11Data
end
